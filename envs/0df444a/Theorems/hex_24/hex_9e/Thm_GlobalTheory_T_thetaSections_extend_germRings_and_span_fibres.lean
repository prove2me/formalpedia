-- Prove2me | Theorems.hex_24.hex_9e.Thm_GlobalTheory_T_thetaSections_extend_germRings_and_span_fibres
-- name    : GlobalTheory.T.thetaSections_extend_germRings_and_span_fibres
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:32:49.438841+00:00
-- url     : https://prove2.me/theorems/249e1625-40be-54bc-a240-c9bf74cb2c47
-- title:
--   T: theta Sections extend germ Rings and span fibres
-- statement:
--   The T construction uses the theta Sections extend germ Rings and span fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibresStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibresStatement.lean#L11-L12

import Mathlib
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaSections_extend_germRings_and_span_fibres : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp B) (o : Obj D l bb s) (A : AnArc (𝓞 E)) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A o.t y) (Γ : Germs) (Ψ : SpecPts Φ Γ), AnFin A → Φ.Rational → ∀ (j : ℕ) [NeZero j], ∃ T' ≥ Ψ.T, ∀ (w : ℂ) (hw : Ψ.T < w.im), T' < w.im → ∃ σt : A.X → ((Fin A.gB → ℂ) → ℂ) → SecP o.t.PP.L (pullback.fst o.t.G.hom (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT)) j, (∀ α, ∀ th ∈ A.Theta j α, ∀ (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ o.t.G) (q' : Over.mk y ⟶ o.t.G) jj, spMap (Γ.R w).val.toRingHom ≫ q.left = q'.left → ⊤ ≤ q.left ⁻¹ᵁ o.t.PP.L.U jj → ((sval (σt α th) (fib q) jj : Γ.R w) : ℂ⸨X⸩) = sval (Φ.sig j α th) (fib q') jj) ∧ ∃ σ₀ : A.X → ((Fin A.gB → ℂ) → ℂ) → SecP o.t.PP.L (pullback.fst o.t.G.hom (Ψ.yw w)) j, (∀ α th (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ o.t.G) (q₀ : Over.mk (Ψ.yw w) ⟶ o.t.G) jj, q₀.left = spMap (Γ.ev w).toRingHom ≫ q.left → ⊤ ≤ q₀.left ⁻¹ᵁ o.t.PP.L.U jj → sval (σ₀ α th) (fib q₀) jj = Γ.ev w (sval (σt α th) (fib q) jj)) ∧ (∀ α, ∀ th ∈ A.Theta j α, ∀ v, HasVal (σ₀ α th) (fib (Ψ.pi w v)) (fun jj => Ψ.fr w jj v) (A.Sum j α th w v)) ∧ ∀ s : SecP o.t.PP.L (pullback.fst o.t.G.hom (Ψ.yw w)) j, ∃ (n : ℕ) (r : Fin n → ℂ) (α : Fin n → A.X) (th : Fin n → (Fin A.gB → ℂ) → ℂ), (∀ i, th i ∈ A.Theta j (α i)) ∧ ∀ (q₀ : Over.mk (Ψ.yw w) ⟶ o.t.G) jj, ⊤ ≤ q₀.left ⁻¹ᵁ o.t.PP.L.U jj → sval s (fib q₀) jj = ∑ i, r i * sval (σ₀ (α i) (th i)) (fib q₀) jj := by sorry
