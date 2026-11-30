-- Prove2me | Theorems.hex_33.hex_b7.Thm_Formalism_IndefR_NX_hkN_comm_diff
-- name    : Formalism.IndefR.NX.hkN_comm_diff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:44.724132+00:00
-- url     : https://prove2.me/theorems/33b7f169-9bdb-590f-9e55-43a89fb3fa32
-- title:
--   NX: hk N comm diff
-- statement:
--   The NX construction uses the hk N comm diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L168-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L168-L174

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
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
variable {v n} {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem Formalism.IndefR.NX.hkN_comm_diff {v' : HeightOneSpectrum (𝓞 F)} (ι : GL (Fin n) (v.adicCompletion F) →* G)
    (ι' : GL (Fin n) (v'.adicCompletion F) →* G) (hc : ∀ a b, ι a * ι' b = ι' b * ι a)
    {χ : GL (Fin n) (v.adicCompletion F) →* ℂ} {χ' : GL (Fin n) (v'.adicCompletion F) →* ℂ}
    (hχ : ∀ κ ∈ Kv v n, χ κ = 1) (hχ' : ∀ κ ∈ Kv v' n, χ' κ = 1)
    {ϖ : v.adicCompletion F} {ϖ' : v'.adicCompletion F} (hϖ : ϖ ≠ 0) (hϖ' : ϖ' ≠ 0) (k k' : ℕ) (φ : G → W) :
    hkN ι χ ϖ k (hkN ι' χ' ϖ' k' φ) = hkN ι' χ' ϖ' k' (hkN ι χ ϖ k φ) := by sorry
