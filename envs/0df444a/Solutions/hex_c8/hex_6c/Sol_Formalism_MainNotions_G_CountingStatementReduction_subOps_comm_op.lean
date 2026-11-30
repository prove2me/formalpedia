-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_comm_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:47.387767+00:00
-- url     : https://prove2.me/submissions/a43bfab1-720a-4024-bf12-ce596e0ab640

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_08.hex_6e.Thm_Formalism_MainNotions_G_CountingStatementReduction_isoProjSet_comm_abs
import Theorems.hex_a3.hex_5b.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_top
import Theorems.hex_18.hex_82.Thm_Formalism_MainNotions_G_GLWeightTheory_disjoint_letters_commute
import Theorems.hex_ca.hex_42.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_operator_union_add
import Theorems.hex_9a.hex_a4.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_stable_commuting
import Theorems.hex_23.hex_67.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_stable_gl_operator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) {n' : ℕ} (Lt : Letters (Fin N)) (S S' : Set (Fin N)) (hS : S ⊆ S')
    (φ : Fin n → Fin r) (φ' : Fin n' → Fin r) (hφ : ∀ a, ∃ a', φ' a = φ a')
    (hRep : IsGLRep (subOps K Lt S φ)) (T : Set (Fin n → ℤ)) (e : Module.End K (MvPolynomial (Fin N × Fin r) K))
    (he : IsIsoProjSet (subOps K Lt S φ) T e) (a b : Fin n') :
    e * subOps K Lt S' φ' a b = subOps K Lt S' φ' a b * e := by
  refine isoProjSet_comm_abs _ (subOps_top D Lt S φ hRep) T e he _ ?_
  intro mu x hx
  obtain ⟨a', ha⟩ := hφ a
  obtain ⟨b', hb⟩ := hφ b
  have h1 : subOps K Lt S' φ' a b = subOps K Lt S φ a' b' + glOps K r Lt (S' \ S) (φ' a) (φ' b) := by
    have := gl_operator_union_add (K := K) Lt S S' hS (φ' a) (φ' b)
    rw [ha, hb] at this ⊢
    show glOps K r Lt S' (φ' a) (φ' b) = _
    rw [ha, hb]
    exact this
  rw [h1, LinearMap.add_apply]
  refine Submodule.add_mem _ (isotypic_stable_gl_operator _ mu a' b' x hx) ?_
  refine isotypic_stable_commuting _ _ (fun c d => ?_) mu x hx
  exact (disjoint_letters_commute (K := K) Lt S (S' \ S) Set.disjoint_sdiff_right (φ c) (φ d) (φ' a) (φ' b)).symm
end Formalism.MainNotions.G.CountingStatementReduction
