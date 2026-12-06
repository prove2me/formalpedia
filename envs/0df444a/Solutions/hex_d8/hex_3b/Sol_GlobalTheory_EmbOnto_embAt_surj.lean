-- Prove2me | solution 1 for GlobalTheory.EmbOnto.embAt_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:33.023885+00:00
-- url     : https://prove2.me/submissions/eda1c682-f61f-4da2-9bc4-027e56bfdf87

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapToModel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbAtSurj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G GlobalTheory.Frames GlobalTheory.HTLat
open scoped NNReal
open GlobalTheory GlobalTheory.EmbOnto
namespace GlobalTheory.EmbOnto
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra c.F C] (φ : E →+* C) :
    ∃ σ : E →+* ℂ, embAt c C σ = φ := by
  have hinj : Function.Injective (fun σ : E →+* ℂ => embAt c C σ) := by
    intro σ τ h
    ext a
    have h1 : embF c σ a = embF c τ a := (algebraMap c.F C).injective (DFunLike.congr_fun h a)
    have h2 := congrArg (fun x : c.F => (x : ℂ)) h1
    exact h2
  have hb := Function.Injective.bijective_of_nat_card_le hinj (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, NumberField.Embeddings.card,
      NumberField.Embeddings.card])
  exact hb.2 φ
end GlobalTheory.EmbOnto
