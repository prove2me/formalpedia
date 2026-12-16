-- Prove2me | solution 1 for GlobalTheory.TwU.MuUnr.exists_underSB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:19.547627+00:00
-- url     : https://prove2.me/submissions/863c6e48-8468-4a50-906d-ac9b1305caa1

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_80.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfFibres
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Theorems.hex_b1.hex_66.Thm_GlobalTheory_TwU_MuUnr_isOver_conjP
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.MuUnr
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace GlobalTheory.TwU.MuUnr
theorem _root_.solution (t : KerEntTied ex) (μ : D.what₂.Tup) (P : HeightOneSpectrum (𝓞 t.X.E)) (k : Fin 2)
    (hk : ((t.Pr.g k : ℕ) : 𝓞 t.X.E) ∈ P.asIdeal) : ∃ v, UnderSB t μ v ∧ IsOver v (seamP t.seam P) := by
  classical
  have hPr := t.pr_ok
  let v : HeightOneSpectrum (𝓞 D.host.F) := (seamP t.seam P).under (𝓞 D.host.F)
  have hv : IsOver v (seamP t.seam P) := rfl
  refine ⟨v, ?_, hv⟩
  have h0 : t.X.conjO (t.Pr.piG k) ≠ 0 := by
    refine right_ne_zero_of_mul (a := t.Pr.piG k) ?_
    rw [hPr.piG_norm k]
    exact_mod_cast (hPr.g_prime k).ne_zero
  have hsub : ∀ Q, Q ∈ t.Pr.vG k → Q ∈ SB t μ := fun Q hQ => Finset.mem_union_left _ (by
    unfold Primes.vGs
    rw [Finset.mem_union]
    fin_cases k
    exacts [Or.inl hQ, Or.inr hQ])
  rw [← hPr.piG_norm k] at hk
  rcases P.isPrime.mem_or_mem hk with h | h
  · refine ⟨conjPrime₂ P, hsub _ ((Formalism.L2.Col.mem_divs h0 _).2 ?_), isOver_conjP t v P hv⟩
    rw [mem_conjP]
    exact (cO_cO (t.Pr.piG k)).symm ▸ h
  · exact ⟨P, hsub _ ((Formalism.L2.Col.mem_divs h0 _).2 h), hv⟩
end GlobalTheory.TwU.MuUnr
