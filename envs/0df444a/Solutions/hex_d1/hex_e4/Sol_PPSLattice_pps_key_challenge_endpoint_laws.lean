-- Prove2me | solution 1 for PPSLattice.pps_key_challenge_endpoint_laws
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:50:52.459849+00:00
-- url     : https://prove2.me/submissions/137d42ae-4354-4bec-9aff-820df0a1f504

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

theorem construction46_skEnc_eq_garbLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key gk : Str) (i : ℕ) (mu : Str) :
    (construction46 P K sC H F G).skEnc lam N crs (BeyondDS.tup [key,gk]) i mu =
      (ppsGarbCipherLaw P K G lam N crs gk i mu).bind fun garbled =>
        (AvgPHETH.uniformDist lam).map fun t => BeyondDS.tup [t, xorStr (F.eval key t) garbled] := by
  simp only [construction46, ppsGarbCipherLaw, PMF.bind_bind,
    BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]

/-- With a supplied equivocated key, the common secret-key challenge is Hybrid 2. -/
theorem ppsKeyChallenge_eq_hybrid2 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsKeyChallengeGame P K sC H F G payload true A lam (equivocatedKeyLaw F lam) =
      ppsHybrid23 P K sC H F G payload false A lam := by
  unfold ppsKeyChallengeGame ppsHybrid23
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit,if_true,Bool.false_eq_true,if_false]
    congr 1
    funext nonce
    congr 1
    funext crs
    congr 1
    funext gk
    unfold equivocatedKeyLaw ppsHybrid2Run ppsFixedKeyOutput
    dsimp only
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    congr 1
    funext eqKey
    let N := decBin ((BeyondDS.untup initial.2).getD 0 [])
    let istar := decBin ((BeyondDS.untup initial.2).getD 1 [])
    let mu := if payload then PMF.pure ((BeyondDS.untup initial.2).getD 2 [])
      else AvgPHETH.uniformDist lam
    let keys := (AvgPHETH.uniformDist (c46L P sC G lam N)).bind (F.sim2 eqKey)
    let draw := mu.bind (ppsGarbCipherLaw P K G lam N crs gk istar)
    let observe (key Ct : Str) :=
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload nonce (fun S => ppsFixedKeyOutput P H G lam N crs gk key S)
        (A.p.eval lam) initial.1
        (BeyondDS.tup [crs,BeyondDS.tup [nonce,xorStr (F.eval key nonce) Ct]])
    simpa only [keys,draw,observe,PMF.bind_bind,ppsFixedKeyOutput,N,istar,mu] using
      PMF.bind_comm keys draw observe
  · simp only [if_neg hInit]

/-- With a supplied equivocated key, the common public challenge is Hybrid 10. -/
theorem ppsKeyChallenge_eq_hybrid10 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsKeyChallengeGame P K sC H F G payload false A lam (equivocatedKeyLaw F lam) =
      ppsHybrid910 P K sC H F G payload true A lam := by
  unfold ppsKeyChallengeGame ppsHybrid910
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit,if_true,Bool.false_eq_true,if_false]
    congr 1
    funext nonce
    congr 1
    funext crs
    congr 1
    funext gk
    unfold equivocatedKeyLaw ppsHybrid10Run ppsFixedKeyOutput
    dsimp only
    simp only [PMF.bind_bind]
    congr 1
    funext eqKey
    rw [PMF.bind_comm]
    congr 1
    funext T
    rw [PMF.bind_comm]
  · simp only [if_neg hInit]


private theorem construction46_key_fixed_eq (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs gk key : Str) (S : Finset ℕ) :
    (construction46 P K sC H F G).kgen lam N crs (BeyondDS.tup [key,gk]) S =
      ppsFixedKeyOutput P H G lam N crs gk key S := by
  simp only [construction46,ppsFixedKeyOutput,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ]

/-- Making the original final key-generation kernel explicit leaves the
nonce-abort continuation unchanged. -/
theorem runMiddleHybrid_fixedKey_eq_abort (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk key nonce : Str) (payload : Bool) :
    ∀ (fuel : ℕ) (state input : Str),
      ppsRunAbortQuery (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload (fun ct => decide (ciphertextNonce ct = nonce)) fuel state input =
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload nonce (ppsFixedKeyOutput P H G lam N crs gk key) fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    rfl
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => rfl
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid,construction46_key_fixed_eq]
      · simp only [if_neg valid]
    | query i mu =>
      by_cases valid : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos valid]
        congr 1
        funext ct
        by_cases cut : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos cut]
        · simp only [if_neg cut]
          exact ih r.1 ct
      · simp only [if_neg valid]
        exact ih r.1 []

private theorem ciphertextNonce_tup (nonce T : Str) :
    ciphertextNonce (BeyondDS.tup [nonce,T]) = nonce := by
  simp only [ciphertextNonce,BeyondDS.untup_tup_checked,List.getD_cons_zero]

/-- Sampling the challenge nonce early and exposing the ordinary key law gives
the original game with nonce collision aborts, in either challenge branch. -/
theorem ppsKeyChallenge_eq_original_abort (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsKeyChallengeGame P K sC H F G payload secret A lam (fun L _ => F.setup lam L) =
      ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam secret := by
  unfold ppsKeyChallengeGame ppsGuessAbortNonce
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit]
    let N := decBin ((BeyondDS.untup initial.2).getD 0 [])
    let i := decBin ((BeyondDS.untup initial.2).getD 1 [])
    let m := if payload then PMF.pure ((BeyondDS.untup initial.2).getD 2 [])
      else AvgPHETH.uniformDist lam
    let E := construction46 P K sC H F G
    let L := c46L P sC G lam N
    let clocks := AvgPHETH.uniformDist lam
    let keys := F.setup lam L
    let garblers := G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)
    rw [PMF.bind_comm clocks (E.gsetup lam N)]
    congr 1
    funext crs
    rw [PMF.bind_comm clocks garblers]
    have hSetup : E.mskgen lam N crs =
      keys.bind fun key => garblers.map fun gk => BeyondDS.tup [key,gk] := rfl
    rw [hSetup,PMF.bind_bind]
    simp only [PMF.bind_map,Function.comp_def]
    rw [PMF.bind_comm keys garblers]
    congr 1
    funext gk
    rw [PMF.bind_comm clocks keys]
    congr 1
    funext key
    cases secret
    · simp only [Bool.false_eq_true,if_false]
      rw [show E.pkEnc lam N crs i = clocks.bind
        (fun nonce => (AvgPHETH.uniformDist L).map fun T => BeyondDS.tup [nonce,T]) from rfl,
        PMF.bind_bind]
      simp only [PMF.bind_map,Function.comp_def,ciphertextNonce_tup,runMiddleHybrid_fixedKey_eq_abort]
      rfl
    · simp only [if_true]
      simp only [construction46_skEnc_eq_garbLaw, PMF.bind_bind,PMF.bind_map,Function.comp_def,
        ciphertextNonce_tup,runMiddleHybrid_fixedKey_eq_abort]
      let draw := m.bind (ppsGarbCipherLaw P K G lam N crs gk i)
      let observe (nonce Ct : Str) :=
        runMiddleHybrid E A lam N crs (BeyondDS.tup [key,gk])
          i payload nonce (ppsFixedKeyOutput P H G lam N crs gk key) (A.p.eval lam) initial.1
          (BeyondDS.tup [crs,BeyondDS.tup [nonce,xorStr (F.eval key nonce) Ct]])
      simpa only [clocks,draw,m,E,N,i,observe,PMF.bind_bind] using PMF.bind_comm clocks draw observe
  · simp only [if_neg hInit]

theorem _root_.solution (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    (∀ secret, ppsKeyChallengeGame P K sC H F G payload secret A lam (fun L _ => F.setup lam L) =
      ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam secret) ∧
    ppsKeyChallengeGame P K sC H F G payload true A lam (equivocatedKeyLaw F lam) =
      ppsHybrid23 P K sC H F G payload false A lam ∧
    ppsKeyChallengeGame P K sC H F G payload false A lam (equivocatedKeyLaw F lam) =
      ppsHybrid910 P K sC H F G payload true A lam := by
  exact ⟨fun secret => ppsKeyChallenge_eq_original_abort P K sC H F G payload secret A lam,
    ppsKeyChallenge_eq_hybrid2 P K sC H F G payload A lam,
    ppsKeyChallenge_eq_hybrid10 P K sC H F G payload A lam⟩

end PPSLattice

#print axioms solution
