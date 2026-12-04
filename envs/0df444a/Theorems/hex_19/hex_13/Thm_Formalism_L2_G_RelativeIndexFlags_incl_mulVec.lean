-- Prove2me | Theorems.hex_19.hex_13.Thm_Formalism_L2_G_RelativeIndexFlags_incl_mulVec
-- name    : Formalism.L2.G.RelativeIndexFlags.incl_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:35.94124+00:00
-- url     : https://prove2.me/theorems/19133aaf-92dc-519e-8a57-437e2d63af56
-- title:
--   Relative Index Flags: incl mul Vec
-- statement:
--   The Relative Index Flags construction uses the incl mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L60-L64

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

theorem Formalism.L2.G.RelativeIndexFlags.incl_mulVec (M : Matrix (Fin n) (Fin n) E) (y : Fin n → E) :
    M.map (inclE (F := F) (v.adicCompletion F)) *ᵥ (fun i => inclE (F := F) (v.adicCompletion F) (y i)) =
      fun i => inclE (F := F) (v.adicCompletion F) ((M *ᵥ y) i) := by sorry
