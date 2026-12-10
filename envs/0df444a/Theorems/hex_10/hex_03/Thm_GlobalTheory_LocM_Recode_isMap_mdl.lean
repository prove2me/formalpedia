-- Prove2me | Theorems.hex_10.hex_03.Thm_GlobalTheory_LocM_Recode_isMap_mdl
-- name    : GlobalTheory.LocM.Recode.isMap_mdl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:13:26.863935+00:00
-- url     : https://prove2.me/theorems/1003f44a-19e9-5249-bcc7-a521e1d89df9
-- title:
--   Recode: is Map mdl
-- statement:
--   The Recode construction uses the is Map mdl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPullbackOfNormalFlatProj.lean#L248-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPullbackOfNormalFlatProj.lean#L248-L269

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ShFam GlobalTheory.LocM
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Recode
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable (Z : Mdl Y i₀) {n : ℕ} (I : (PSpace (Z.i.c.V W) n).IdealSheafData) (f : I.subscheme ⟶ Z.X) {U : Z.X.Opens}
  {j : U.toScheme ⟶ I.subscheme} (hU : (U : Set Z.X) = Z.opn) (hp : IsPullback j (𝟙 U.toScheme) f U.ι)

theorem GlobalTheory.LocM.Recode.isMap_mdl (hs : f ≫ Z.s = I.subschemeι ≫ PSpace.str _ n) (hn : IsNormalScheme I.subscheme) (hf : Flat (f ≫ Z.s))
    (hd : Dense (Set.range j)) (Z₂ : Mdl Y i₀) (f₂ : I.subscheme ⟶ Z₂.X) (hc : Corr Z Z₂)
    (h : ∀ (k : Type) [Field k] (w : Sp k ⟶ U.toScheme), NatImg Z Z₂ (w ≫ U.ι) (w ≫ j ≫ f₂)) :
    IsMap (mdl Z I f hU hp hs hn hf hd) Z₂ f₂ := by sorry
