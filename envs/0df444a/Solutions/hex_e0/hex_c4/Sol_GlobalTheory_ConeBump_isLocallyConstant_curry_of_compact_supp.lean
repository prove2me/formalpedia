-- Prove2me | solution 1 for GlobalTheory.ConeBump.isLocallyConstant_curry_of_compact_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:41.854853+00:00
-- url     : https://prove2.me/submissions/685358ad-693b-474e-a95e-a4813fd15e11

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSchwartzIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeBump
namespace GlobalTheory.ConeBump
theorem _root_.solution {P Q Z : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [Zero Z] (f : P → Q → Z) (C : Set Q) (hC : IsCompact C)
    (hlc : IsLocallyConstant (Function.uncurry f)) (hsupp : ∀ p q, q ∉ C → f p q = 0) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p₀
  have hh : IsLocallyConstant (fun x : P × Q => (Function.uncurry f x, f p₀ x.2)) :=
    hlc.prodMk (hlc.comp_continuous (continuous_const.prodMk continuous_snd))
  have hn : IsOpen {x : P × Q | f x.1 x.2 = f p₀ x.2} :=
    hh {z : Z × Z | z.1 = z.2}
  obtain ⟨u, v, hu, hv, hpu, hCv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hC hn (by
      rintro ⟨p, q⟩ ⟨hp, -⟩
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl)
  filter_upwards [hu.mem_nhds (hpu rfl)] with p hp
  funext q
  by_cases hq : q ∈ C
  · exact huv (Set.mk_mem_prod hp (hCv hq))
  · rw [hsupp p q hq, hsupp p₀ q hq]
end GlobalTheory.ConeBump
