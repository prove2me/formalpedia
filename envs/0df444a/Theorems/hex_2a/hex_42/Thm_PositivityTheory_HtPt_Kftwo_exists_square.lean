-- Prove2me | Theorems.hex_2a.hex_42.Thm_PositivityTheory_HtPt_Kftwo_exists_square
-- name    : PositivityTheory.HtPt.Kftwo.exists_square
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:23.098029+00:00
-- url     : https://prove2.me/theorems/2a42b407-e55d-52fe-8561-f2ecebde9c80
-- title:
--   Kftwo: exists square
-- statement:
--   The Kftwo construction uses the exists square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoSquare.lean#L251-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoSquare.lean#L251-L287

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieCombIffProd
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_fc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFibrePowerAndExternalTensorSectionNonzeroClo
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_75.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoSquare
import Theorems.hex_df.hex_3f.Thm_GlobalTheory_GenericIso_exists_square
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_KnownTwist_exists_square
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_SiegelComparison_exists_square
import Theorems.hex_a0.hex_f8.Thm_GlobalTheory_SquarePol_exists_square
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_48.hex_4f.Thm_GlobalTheory_TorsionTranslate_exists_square
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels GlobalTheory.KeyUnitModels
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable {E E' : Type} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [IsCMField E']
  {H : Host E} {H' : Host E'}

theorem PositivityTheory.HtPt.Kftwo.exists_square (Q : PairHost H H') {V K : Type} [CommRing V] [IsLocalRing V] [Field K] (f : V →+* K)
    (t : SAB H (Sp V)) (θ : t.PP.L.Sec) {n : ℕ} (w : Fin n → (epsR V ⟶ t.G)) (x y : KeyIn K)
    (hx : IsFibreOf x t.G t.PP.L t.PP.rig θ w f) (hw : IsLieBasis w) (hθ : NonzeroClosed (X := t.G) θ)
    (hy : GlobalTheory.KeyPow.IsKeyPow y x 2) :
    ∃ (T : SAB H' (Sp V)) (s : T.G ≅ T.G) (θ₂ : T.PP.L.Sec) (m : ℕ) (w₂ : Fin m → (epsR V ⟶ T.G)),
      IsMonHom s.hom ∧ (∀ a, T.act.act (Q.σ a) ≫ s.hom = s.hom ≫ T.act.act a) ∧ IsLieBasis w₂ ∧
      NonzeroClosed (X := T.G) θ₂ ∧ IsFibreOf y T.G T.PP.L T.PP.rig θ₂ w₂ f := by sorry
