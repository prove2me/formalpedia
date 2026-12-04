-- Prove2me | Theorems.hex_3d.hex_e9.Thm_GlobalTheory_FibrePull_exists_fpts_pull
-- name    : GlobalTheory.FibrePull.exists_fpts_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:54.414793+00:00
-- url     : https://prove2.me/theorems/3de9d02f-753b-566b-a633-c085bfb04343
-- title:
--   Fibre Pull: exists fpts pull
-- statement:
--   The Fibre Pull construction uses the exists fpts pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFptsPull.lean#L227-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFptsPull.lean#L227-L233

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]

theorem GlobalTheory.FibrePull.exists_fpts_pull : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (V : Type) [AddCommGroup V] (act : 𝓞 E → V → V) (I : ℕ → Type) (φ : ∀ j, I j → V → F) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l bb s) (y : Sp F ⟶ S) (s' : Sp F ⟶ Sp B) (Θ : FPts act o.t y φ), y ≫ s = s' → ∃ (o' : Obj D l bb s') (m : ObjMap o' o y) (w : LB.Iso o'.t.PP.L (o.t.PP.L.pull m.toSABMap.φ)) (Θ' : FPts act o'.t (𝟙 _) φ), IsRigIso m.toSABMap.cm o'.t.PP o.t.PP w ∧ (∀ v, (Θ'.x v).left ≫ m.toSABMap.φ = (Θ.x v).left ∧ ∀ j j', ⊤ ≤ (Θ'.x v).left ⁻¹ᵁ (LB.div (o.t.PP.L.pull m.toSABMap.φ) o'.t.PP.L).U (fun _ => j, j') → Θ.τ v j = valR (Θ'.x v).left _ (w.s (fun _ => j, j')).val * Θ'.τ v j') ∧ ∀ k ψ (p : Over.mk y ⟶ o.t.G) (p' : Over.mk (𝟙 (Sp F)) ⟶ o'.t.G), 1 ≤ k → p'.left ≫ m.toSABMap.φ = p.left → Θ.Lev k p ψ → Θ'.Lev k p' ψ := by sorry
