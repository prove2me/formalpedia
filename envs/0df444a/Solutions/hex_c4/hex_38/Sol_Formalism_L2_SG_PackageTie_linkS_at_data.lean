-- Prove2me | solution 1 for Formalism.L2.SG.PackageTie.linkS_at_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:15.787214+00:00
-- url     : https://prove2.me/submissions/058a433c-7b45-45ea-b716-6f4ced50f0c2

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Theorems.hex_7d.hex_0b.Thm_Formalism_L2_SG_PackageTie_normSq_K0_eq_hilbertSchmidt
import Theorems.hex_ce.hex_a9.Thm_Formalism_L2_SG_PackageTie_rpow_neg_six

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable (D : D7) (L : SizeData₂ D)
namespace Formalism.L2.SG.PackageTie
theorem _root_.solution {u u' : D.what₂.Word} {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (e : τ ≃ D.s.Term u u') (J : (D.s.Cu u' →L[ℂ] D.s.Cu u) →ₗ[ℂ] H)
    (hT : TieAt D.s u u' X e J) (hexp : KExpansion D.s u u') (habs : KAbsConv D.s u u')
    (hid : ∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0) (hK2 : Kpp D.s u u' = 0) (hb : 0 ≤ L.sc.b)
    (hPB : ‖X.K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar)) :
    L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar := by
  have h1 : L.hsSq u u' = ‖X.K0‖ ^ 2 := (normSq_K0_eq_hilbertSchmidt hT hexp habs hid hK2).symm
  rw [h1, rpow_neg_six hb]
  calc ‖X.K0‖ ^ 2 ≤ _ := hPB
    _ = _ := by ring
end Formalism.L2.SG.PackageTie
