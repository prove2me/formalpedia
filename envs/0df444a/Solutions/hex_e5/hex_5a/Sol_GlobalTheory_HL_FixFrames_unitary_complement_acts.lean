-- Prove2me | solution 1 for GlobalTheory.HL.FixFrames.unitary_complement_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:54:23.579632+00:00
-- url     : https://prove2.me/submissions/9fc2d706-74e9-43ae-8e1c-e5fbb3523fc7

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_dd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTermsStatement
import Definitions.hex_e0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolumeStatement
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_13.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameUnipotentExchangingDualIsotropicStatement
import Definitions.hex_bf.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryNormalisesStabil
import Theorems.hex_a9.hex_25.Thm_GlobalTheory_HL_FixFrames_fix
import Theorems.hex_73.hex_4d.Thm_GlobalTheory_HL_FixFrames_spanTo_le_ME
import Theorems.hex_1a.hex_b2.Thm_P2M_GlobalTheory_HL_FixFrames_spanTo_le_ME__f1f59db8b0cb
import Theorems.hex_7f.hex_25.Thm_GlobalTheory_HL_FixFrames_f_mem
import Theorems.hex_f4.hex_d3.Thm_P2M_GlobalTheory_HL_FixFrames_f__mem_c4d0478f0216
import Theorems.hex_95.hex_ae.Thm_GlobalTheory_HL_FixFrames_normalises
import Theorems.hex_e7.hex_d8.Thm_GlobalTheory_HL_FixFrames_graph_move
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_HL_FixFrames_mu_move
import Theorems.hex_42.hex_ea.Thm_GlobalTheory_HL_FixFrames_inner_transport
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_HL_FixFrames_psiOf_conj
import Theorems.hex_d6.hex_2a.Thm_GlobalTheory_HL_FixFrames_psiOf_fix
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_FrameAct_inTh_iff
import Theorems.hex_a9.hex_41.Thm_GlobalTheory_FrameAct_spanTo_map
import Theorems.hex_f8.hex_a5.Thm_GlobalTheory_FrameAct_wit_spec
import Theorems.hex_88.hex_f8.Thm_GlobalTheory_FramePsi_psi_unitary_character
import Theorems.hex_cc.hex_4d.Thm_GlobalTheory_T_term_invariants_independent_of_witnesses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory.HL.FixFrames GlobalTheory.FrameAct
namespace GlobalTheory.HL.FixFrames
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), ∀ h ∈ S.H0, (∀ s ∈ S.St, h * s * h⁻¹ ∈ S.St) ∧ ∀ (d : S.Datum) (Λ : Submodule L.O S.V), S.IsTerm d Λ → S.IsTerm (h • d) (h • Λ) ∧ S.om (h • d) (h • Λ) = S.om d Λ ∧ S.mu (h • Λ) = S.mu Λ := by
  intro F _ _ _ _ _ E _ _ _ L r k S h hh
  obtain ⟨nN, nN', nSt⟩ := normalises S hh
  refine ⟨nSt, fun d Λ H => ?_⟩
  have hh' : h⁻¹ ∈ S.H0 := S.H0.inv_mem hh
  have hfixf : ∀ a, h (S.f a) = S.f a := fun a => fix S hh (f_mem S a)
  have hfixf' : ∀ a, h (S.f' a) = S.f' a := fun a => fix S hh (f'_mem S a)
  have ifixf : ∀ a, h⁻¹ (S.f a) = S.f a := fun a => fix S hh' (f_mem S a)
  have ifixf' : ∀ a, h⁻¹ (S.f' a) = S.f' a := fun a => fix S hh' (f'_mem S a)
  have W0 := wit_spec S d Λ H
  obtain ⟨iA, iA', hn, hn', e1, e2, cg, gr⟩ := W0
  obtain ⟨jA, m, hm, mfix, em⟩ :=
    inner_transport S S.f S.es _ S.gram S.dual S.iso h hh.1 hfixf d.1 iA
  obtain ⟨jA', m', hm', mfix', em'⟩ :=
    inner_transport S S.f' S.es' _ S.gram' S.dual' S.iso' h hh.1 hfixf' d.2.1 iA'
  have W1 : S.IsTermW (h • d) (h • Λ) (h * (S.wit d Λ).1 * h⁻¹ * m) (h * (S.wit d Λ).2 * h⁻¹ * m') := by
    refine ⟨jA, jA', S.N.mul_mem (nN _ hn) hm, S.N'.mul_mem (nN' _ hn') hm', ?_, ?_, fun b => ?_, ?_⟩
    · show h • Λ = (h * (S.wit d Λ).1 * h⁻¹ * m) • S.stdLat S.f S.es (h • d.1)
      rw [mul_smul, em, mul_smul, inv_smul_smul, mul_smul, ← e1]
    · show h • Λ = (h * (S.wit d Λ).2 * h⁻¹ * m') • S.stdLat S.f' S.es' (h • d.2.1)
      rw [mul_smul, em', mul_smul, inv_smul_smul, mul_smul, ← e2]
    · have e : (h * (S.wit d Λ).2 * h⁻¹ * m') (S.f' b) - (h * (S.wit d Λ).1 * h⁻¹ * m) (S.f b) =
          h ((S.wit d Λ).2 (S.f' b) - (S.wit d Λ).1 (S.f b)) := by
        change h ((S.wit d Λ).2 (h⁻¹ (m' (S.f' b)))) - h ((S.wit d Λ).1 (h⁻¹ (m (S.f b)))) = _
        rw [mfix', mfix, ifixf', ifixf, map_sub]
      rw [e, inTh_iff]
      exact cg b
    · show h • d.2.2 = S.graphOf (h • Λ)
      rw [gr, graph_move S hh Λ]
  have hmemN : ∀ b, (h * (S.wit d Λ).1 * h⁻¹) (S.f b) = (S.wit d Λ).1 (S.f b) := fun b => by
    change h ((S.wit d Λ).1 (h⁻¹ (S.f b))) = _
    rw [ifixf]
    exact fix S hh (spanTo_le_ME S (r + 1)
      (spanTo_map S S.f _ S.gram _ hn (r + 1) _ (Submodule.subset_span ⟨b, b.2, rfl⟩)))
  have hmemN' : ∀ b, (h * (S.wit d Λ).2 * h⁻¹) (S.f' b) = (S.wit d Λ).2 (S.f' b) := fun b => by
    change h ((S.wit d Λ).2 (h⁻¹ (S.f' b))) = _
    rw [ifixf']
    exact fix S hh (spanTo_le_ME' S (r + 1)
      (spanTo_map S S.f' _ S.gram' _ hn' (r + 1) _ (Submodule.subset_span ⟨b, b.2, rfl⟩)))
  obtain ⟨o1, -⟩ := GlobalTheory.T.term_invariants_independent_of_witnesses L r k S _ _ _ _ W1
  obtain ⟨o0, -⟩ := GlobalTheory.T.term_invariants_independent_of_witnesses L r k S _ _ _ _ (wit_spec S d Λ H)
  obtain ⟨p1, p2, -⟩ := GlobalTheory.FramePsi.psi_unitary_character L r k S
  have q1 : S.psi (h * (S.wit d Λ).1 * h⁻¹ * m) = S.psi (S.wit d Λ).1 := by
    rw [p1 _ (nN _ hn) _ hm]
    unfold Frames.psi
    rw [psiOf_conj S _ _ _ _ hmemN, psiOf_fix S _ _ S.dual m mfix, mul_one]
  have q2 : S.psi' (h * (S.wit d Λ).2 * h⁻¹ * m') = S.psi' (S.wit d Λ).2 := by
    rw [p2 _ (nN' _ hn') _ hm']
    unfold Frames.psi'
    rw [psiOf_conj S _ _ _ _ hmemN', psiOf_fix S _ _ S.dual' m' mfix', mul_one]
  refine ⟨⟨(_, _), W1⟩, ?_, mu_move S hh Λ⟩
  rw [o1, o0, q1, q2]
end GlobalTheory.HL.FixFrames
