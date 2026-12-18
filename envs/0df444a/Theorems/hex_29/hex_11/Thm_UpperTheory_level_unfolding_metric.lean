-- Prove2me | Theorems.hex_29.hex_11.Thm_UpperTheory_level_unfolding_metric
-- name    : UpperTheory.level_unfolding_metric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:42:15.346519+00:00
-- url     : https://prove2.me/theorems/2911c432-4dca-5f2a-a0ff-e86ca916883d
-- title:
--   Upper Theory: level unfolding metric
-- statement:
--   The Upper Theory construction uses the level unfolding metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelUnfoldingMetric.lean#L12-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelUnfoldingMetric.lean#L12-L67

import Mathlib
import Definitions.hex_cb.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagTorusGenericPoint
import Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo

theorem UpperTheory.level_unfolding_metric :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} {O : Type} [CommRing O] {β : O →+* i₀.c.F} {Z : LocM.Mdl Y i₀} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β} {F : Type} [Field F] {e : F ≃+* i₀.c.F} {σ : i₀.c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf (Xo i₀.l) i₀.c σ N} (Φ : FlagTor T e U) (L : Lev Z T), (∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) → ∀ {k : Type} [Field k] (w : Sp k ⟶ Z.X) (c c' : U.Comp) (q : Sp k ⟶ (Φ.C c).Y.X) (q' : Sp k ⟶ (Φ.C c').Y.X), Match L (Φ.C c) w q → Match L (Φ.C c') w q' → (⟨c, q⟩ : Σ c : U.Comp, (Sp k ⟶ (Φ.C c).Y.X)) = ⟨c', q'⟩ := by sorry
