-- Prove2me | Theorems.hex_32.hex_ee.Thm_P2M_Formalism_L2_G_RelativeIndexFlags_natCast_smul__7be406cff7b3
-- name    : P2M_Formalism_L2_G_RelativeIndexFlags_natCast_smul__7be406cff7b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:00:59.496303+00:00
-- url     : https://prove2.me/theorems/32ee5fe9-9443-568a-bbc1-7f744726c085
-- title:
--   P2 M Formalism L2 G Relative Index Flags nat Cast smul  7be406cff7b3: P2 M Formalism L2 G Relative Index Flags nat Cast smul  7be406cff7b3
-- statement:
--   The P2 M Formalism L2 G Relative Index Flags nat Cast smul  7be406cff7b3 construction uses the P2 M Formalism L2 G Relative Index Flags nat Cast smul  7be406cff7b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L112-L115

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_L2_G_RelativeIndexFlags_natCast_smul__7be406cff7b3 (s : ℕ) (x : Fin n → E) : (algebraMap (𝓞 F) (𝓞 E) (s : 𝓞 F)) • x = (s : E) • x := by sorry

alias «Formalism».«L2».«G».«RelativeIndexFlags».«natCast_smul'» := P2M_Formalism_L2_G_RelativeIndexFlags_natCast_smul__7be406cff7b3
