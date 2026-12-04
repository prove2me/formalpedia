-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.sc_orient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:43:44.905025+00:00
-- url     : https://prove2.me/submissions/1cd75894-a211-44db-abc8-c25420610b99

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_81.hex_61.Thm_Formalism_MainNotions_Gaps_LG_sc_val_lt_one
import Theorems.hex_ea.hex_4a.Thm_Formalism_MainNotions_Gaps_LG_sc_left_mem
import Theorems.hex_ec.hex_ab.Thm_Formalism_MainNotions_Gaps_LG_sc_sig_fst
import Theorems.hex_e4.hex_17.Thm_Formalism_MainNotions_Gaps_LG_sc_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (s : SplitCore σ v) (a : 𝓞 E) (g : 𝓞 F)
    (hg : g ∈ v.asIdeal) (h : (a : E) * σ a = algebraMap F E (g : F)) :
    Nonempty (SplitAt σ v (σ (a : E))) := by
  have hn := sc_norm s (a : E) (g : F) h
  have hi := (s.int _).1 (sc_left_mem v a)
  have hv := sc_val_lt_one v g hg
  have hv' : Valued.v (s.φ ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 *
      Valued.v (s.φ ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 < 1 := by
    rw [← map_mul, hn]; exact hv
  by_cases h2 : Valued.v (s.φ ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 < 1
  · exact ⟨⟨s.φ, s.sig, s.alg, s.int, by rw [sc_sig_fst]; exact h2⟩⟩
  · have h2' : Valued.v (s.φ ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 = 1 :=
      le_antisymm hi.2 (not_lt.1 h2)
    rw [h2', mul_one] at hv'
    refine ⟨⟨s.swap.φ, s.swap.sig, s.swap.alg, s.swap.int, ?_⟩⟩
    rw [sc_sig_fst]; exact hv'
end Formalism.MainNotions.Gaps.LG
