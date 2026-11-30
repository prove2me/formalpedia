-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeBasic.mem_range_jQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:11:55.67708+00:00
-- url     : https://prove2.me/submissions/5ba3226f-3e02-49f5-add0-190ad680748f

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Theorems.hex_05.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_of_dense_of_maximal
import Theorems.hex_09.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_noetherianSpace_pullback
import Theorems.hex_db.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_exists_integral_multiple_of_injective
import Theorems.hex_df.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_eq_of_specializes_of_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeBasic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.HodgeBasic
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
    (hβ : Function.Injective β) {Ω₀ : Type} [Field Ω₀] (ξ₀ : Sp Ω₀ ⟶ Y.X) (h₀ : IsCptGen ξ₀) (g₀ : O →+* Ω₀)
    (hs : ξ₀ ≫ Y.s = spMap g₀) (hg : Function.Injective g₀) (y : ↥(pullback Y.s (spMap β)))
    (hy : pullback.fst Y.s (spMap β) y = genPt ξ₀) : y ∈ Set.range Y.jQ := by
  have := noetherianSpace_pullback Y.proj β
  have := Y.jQ_open
  have := c.fin
  exact mem_of_dense_of_maximal Y.jQ.isOpenEmbedding.isOpen_range Y.jQ_dense fun y' h' =>
    eq_of_specializes_of_fst Y.s β g₀ ξ₀ h₀ hs hg (exists_integral_multiple_of_injective β hβ) hy h'
end GlobalTheory.CompanionTheory.Ar.HodgeBasic
