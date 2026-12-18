-- Prove2me | Theorems.hex_3f.hex_c6.Thm_GlobalTheory_T_local_model_vertical_letters_setup
-- name    : GlobalTheory.T.local_model_vertical_letters_setup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:07:23.945499+00:00
-- url     : https://prove2.me/theorems/3fc6a436-5dab-5260-a034-24de740d8f4c
-- title:
--   T: local model vertical letters setup
-- statement:
--   The T construction uses the local model vertical letters setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelVerticalLettersSetupStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelVerticalLettersSetupStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetup
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_model_vertical_letters_setup : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : GlobalTheory.LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B₁ B : GlobalTheory.Vert.Model O) (g : GlobalTheory.Vert.Model.Hom B B₁) (h₁ : B₁.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (lw oo : EPres B₁ (𝓞 E)), IsHTPair Z h₁ x lw oo → ∃ lw' oo' : EPres B (𝓞 E), IsHTPair Z (g.f ≫ h₁) x lw' oo' := by sorry
