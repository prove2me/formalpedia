-- Prove2me | Theorems.hex_24.hex_cd.Thm_Formalism_IndefR_NX_opAt_dosetInd_map
-- name    : Formalism.IndefR.NX.opAt_dosetInd_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:10:20.729146+00:00
-- url     : https://prove2.me/theorems/24cdd5ab-85b3-5d11-9009-17c389651205
-- title:
--   NX: op At doset Ind map
-- statement:
--   The NX construction uses the op At doset Ind map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L262-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L262-L268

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

theorem Formalism.IndefR.NX.opAt_dosetInd_map [DecidableEq G] {ι : H →* G} (hι : Function.Injective ι) {KH : Subgroup H}
    {K Kc : Subgroup G} (hKH : ∀ a ∈ KH, ι a ∈ K) (hKc : Kc ≤ K) (hdec : ∀ κ ∈ K, ∃ a ∈ KH, ∃ c ∈ Kc, κ = ι a * c)
    (hcomm : ∀ c ∈ Kc, ∀ y, c * ι y = ι y * c) (hback : ∀ y, ι y ∈ K → y ∈ KH)
    {α : H} {R : Finset H} (hR : IsDCSys KH α R) {φ : G → W} (hφ : RightInv (K : Set G) φ) (g : G) :
    IsDCSys K (ι α) (R.image ι) ∧ opAt ι KH (dosetInd k KH α) φ g = ∑ δ ∈ R.image ι, φ (g * δ) := by sorry
