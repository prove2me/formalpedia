-- Prove2me | Theorems.hex_03.hex_05.Thm_GlobalTheory_T_local_model_letters_presentation
-- name    : GlobalTheory.T.local_model_letters_presentation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:59:04.596648+00:00
-- url     : https://prove2.me/theorems/0305f2f6-b389-5ef8-9508-7dc2b8d5feb8
-- title:
--   T: local model letters presentation
-- statement:
--   The T construction uses the local model letters presentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelLettersPresentationStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelLettersPresentationStatement.lean#L9-L15

import Mathlib
import Definitions.hex_04.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentation
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentationStatement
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
open GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_model_letters_presentation : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
  (h : B.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (oo : EPres B (𝓞 E)) (π : Γ(B.X, ⊤)) (u : oo.E ⟶ oo.E'),
  u ≫ oo.ψ = smulA _ π → IsEqLatPres Z h (fun k => x k.rev) true oo →
    ∃ (lw : EPres B (𝓞 E)) (wl : lw.E ⟶ lw.E'), lw.ψ ≫ wl = smulA _ π ∧ IsEqLatPres Z h x false lw := by sorry
