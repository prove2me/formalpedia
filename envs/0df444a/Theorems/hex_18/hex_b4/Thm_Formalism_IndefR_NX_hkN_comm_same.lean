-- Prove2me | Theorems.hex_18.hex_b4.Thm_Formalism_IndefR_NX_hkN_comm_same
-- name    : Formalism.IndefR.NX.hkN_comm_same
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:42.402098+00:00
-- url     : https://prove2.me/theorems/18b4a759-c600-5642-9312-1c3f45ea9331
-- title:
--   NX: hk N comm same
-- statement:
--   The NX construction uses the hk N comm same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L159-L166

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

theorem Formalism.IndefR.NX.hkN_comm_same (ι : GL (Fin n) (v.adicCompletion F) →* G) {χ : GL (Fin n) (v.adicCompletion F) →* ℂ}
    (hχ : ∀ κ ∈ Kv v n, χ κ = 1) {ϖ : v.adicCompletion F} (hϖ : ϖ ≠ 0) (k k' : ℕ) {φ : G → W}
    (hφ : RightInv (ι '' (Kv v n : Set (GL (Fin n) (v.adicCompletion F)))) φ) :
    hkN ι χ ϖ k (hkN ι χ ϖ k' φ) = hkN ι χ ϖ k' (hkN ι χ ϖ k φ) := by sorry
