-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.finite_of_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:43.278602+00:00
-- url     : https://prove2.me/submissions/15694a4f-37bf-4d9c-a711-8449df936672

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
variable {H : Type} [Group H]
variable {K₀ : Subgroup H}
namespace GlobalTheory.TwOrbFin
theorem _root_.solution (T K : Subgroup H) (hK : K.relIndex K₀ ≠ 0) (D : Set H) (hD : Bnd K₀ D) (P : H → Prop)
    (hP : ∀ x, P x → ∃ t ∈ T, ∃ d ∈ D, x = t * d) :
    {q : DoubleCoset.Quotient (T : Set H) (K : Set H) | P (Quotient.out q)}.Finite := by
  obtain ⟨S, hS⟩ := hD
  haveI : (K.subgroupOf K₀).FiniteIndex := ⟨hK⟩
  haveI : Finite (K₀ ⧸ K.subgroupOf K₀) := Subgroup.finite_quotient_of_finiteIndex
  let R : Set H := Set.range fun c : K₀ ⧸ K.subgroupOf K₀ => ((Quotient.out c : K₀) : H)
  have hR : R.Finite := Set.finite_range _
  have hcov : ∀ k ∈ K₀, ∃ c ∈ R, ∃ l ∈ K, k = c * l := by
    intro k hk
    let c : K₀ ⧸ K.subgroupOf K₀ := QuotientGroup.mk ⟨k, hk⟩
    have h1 : ((Quotient.out c : K₀))⁻¹ * ⟨k, hk⟩ ∈ K.subgroupOf K₀ :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq' c))
    refine ⟨((Quotient.out c : K₀) : H), ⟨c, rfl⟩, ((Quotient.out c : K₀) : H)⁻¹ * k, h1, by group⟩
  refine ((S.finite_toSet.prod hR).image fun sc : H × H => DoubleCoset.mk T K (sc.1 * sc.2)).subset ?_
  intro q hq
  obtain ⟨t, ht, d, hd, hx⟩ := hP _ hq
  obtain ⟨s, hs, k, hk, rfl⟩ := hS d hd
  obtain ⟨c, hc, l, hl, rfl⟩ := hcov k hk
  refine ⟨(s, c), ⟨hs, hc⟩, ?_⟩
  rw [← DoubleCoset.out_eq' T K q, DoubleCoset.eq]
  exact ⟨t, ht, l, hl, by rw [hx]; group⟩
end GlobalTheory.TwOrbFin
