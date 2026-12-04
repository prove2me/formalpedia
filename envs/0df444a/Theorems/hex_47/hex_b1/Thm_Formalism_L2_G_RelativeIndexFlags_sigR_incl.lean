-- Prove2me | Theorems.hex_47.hex_b1.Thm_Formalism_L2_G_RelativeIndexFlags_sigR_incl
-- name    : Formalism.L2.G.RelativeIndexFlags.sigR_incl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:27:57.343724+00:00
-- url     : https://prove2.me/theorems/47b1a63a-5807-5ca5-bf6d-1b1710da27c4
-- title:
--   Relative Index Flags: sig R incl
-- statement:
--   The Relative Index Flags construction uses the sig R incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L131-L133

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)

theorem Formalism.L2.G.RelativeIndexFlags.sigR_incl (a : E) : sigR σ (v.adicCompletion F) (inclE (F := F) (v.adicCompletion F) a) =
    inclE (F := F) (v.adicCompletion F) (σ a) := by sorry
