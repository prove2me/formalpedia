-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.emb_mem_upO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:29:53.334735+00:00
-- url     : https://prove2.me/submissions/f6297701-0b05-4db3-8854-0ff992d4abaa

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {X}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {A : Submodule (𝓞 B.KO) X.Forms} {F : X.Forms} (h : F ∈ A) : emb X la N F ∈ upO X la N A :=
  Submodule.subset_span ⟨F, h, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
