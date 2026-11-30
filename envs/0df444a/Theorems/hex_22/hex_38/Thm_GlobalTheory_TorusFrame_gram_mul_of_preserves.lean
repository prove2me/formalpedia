-- Prove2me | Theorems.hex_22.hex_38.Thm_GlobalTheory_TorusFrame_gram_mul_of_preserves
-- name    : GlobalTheory.TorusFrame.gram_mul_of_preserves
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:33.553993+00:00
-- url     : https://prove2.me/theorems/22385ac4-1ba6-5da5-84ad-962392090b2d
-- title:
--   Torus Frame: gram mul of preserves
-- statement:
--   The Torus Frame construction uses the gram mul of preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalTorusParametrisationOrthonormalFra.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalTorusParametrisationOrthonormalFra.lean#L19-L26

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_8a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementConjugatedByFrameMemSpecialUnitaryStatement
import Definitions.hex_d7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtDiagonalTorusZeroStatement
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentMemSpecialUnitaryLieDiagonalStatement
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularSignFormDiagonalUnimodularStatement
import Definitions.hex_cb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusAnglesOfUnimodularProdOneStatement
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalTorusParametrisationOrthonormalFra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusFrame

theorem GlobalTheory.TorusFrame.gram_mul_of_preserves {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (τ : E →+* ℂ)
    (G : Matrix (Fin r) (Fin r) E) (M x : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ u w, hermC τ G (M *ᵥ u) (M *ᵥ w) = hermC τ G u w) :
    ReciprocityTheory.ChartRestriction.G.FD.gram τ G (M * x) = ReciprocityTheory.ChartRestriction.G.FD.gram τ G x := by sorry
