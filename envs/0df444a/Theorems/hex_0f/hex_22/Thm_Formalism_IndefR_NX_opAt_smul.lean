-- Prove2me | Theorems.hex_0f.hex_22.Thm_Formalism_IndefR_NX_opAt_smul
-- name    : Formalism.IndefR.NX.opAt_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:10:24.388274+00:00
-- url     : https://prove2.me/theorems/0f22797f-7d2b-5246-8fe8-22f9236ad849
-- title:
--   NX: op At smul
-- statement:
--   The NX construction uses the op At smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L217-L223

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]

theorem Formalism.IndefR.NX.opAt_smul (ι : H →* G) (KH : Subgroup H) (c : k) (f : H → k) (φ : G → W) (g : G) (S : Finset (H ⧸ KH))
    (hS : ∀ x : H ⧸ KH, f x.out ≠ 0 → x ∈ S) :
    opAt ι KH (c • f) φ g = c • opAt ι KH f φ g := by sorry
