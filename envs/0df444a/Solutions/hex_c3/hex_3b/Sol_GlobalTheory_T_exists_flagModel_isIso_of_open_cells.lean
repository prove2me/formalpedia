-- Prove2me | solution 1 for GlobalTheory.T.exists_flagModel_isIso_of_open_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:03.249256+00:00
-- url     : https://prove2.me/submissions/7c04d705-6c38-4bf1-a437-785099fb60cd

import Mathlib
import Definitions.hex_78.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelProjectiveEmbedding
import Mathlib
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellFrameChangeTriangular
import Definitions.hex_8b.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelProjectiveEmbeddingStatement
import Theorems.hex_fa.hex_a8.Thm_GlobalTheory_CompanionTheory_FlagMod_flagModel_iso_cells
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (p : GlobalTheory.FlagMod.LowRank.Proj (RingHom.id c.F)) (A : GlobalTheory.FlagMod.FieldFlag.Atlas Y p) (M' : GlobalTheory.FlagMod.FlagModel Y) (g : ∀ en : GlobalTheory.FlagEmb.En Dw.mult, M'.YY ⟶ PSpace c.F (GlobalTheory.FlagEmb.plN A.N en.1)) (κ : ∀ b, GlobalTheory.FlagEmb.Pm Dw.mult → (Sp (GlobalTheory.FlagEmb.CR Dw.mult (A.V b)) ⟶ M'.YY)), (∀ b w, IsOpenImmersion (κ b w)) → GlobalTheory.FlagMod.FieldFlag.Cells A M'.π g κ → SmoothOfRelativeDimension Dw.dim Y.s → ∀ M : GlobalTheory.FlagMod.FlagModel Y, ∃ h : M.YY ⟶ M'.YY, IsIso h ∧ h ≫ M'.π = M.π := by
  first | exact @GlobalTheory.CompanionTheory.FlagMod.flagModel_iso_cells | exact GlobalTheory.CompanionTheory.FlagMod.flagModel_iso_cells | (intros; apply GlobalTheory.CompanionTheory.FlagMod.flagModel_iso_cells <;> assumption)
end _root_.GlobalTheory.T
