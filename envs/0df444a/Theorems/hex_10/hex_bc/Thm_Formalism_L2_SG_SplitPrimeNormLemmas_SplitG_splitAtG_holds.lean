-- Prove2me | Theorems.hex_10.hex_bc.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_SplitG_splitAtG_holds
-- name    : Formalism.L2.SG.SplitPrimeNormLemmas.SplitG.splitAtG_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:58:28.613418+00:00
-- url     : https://prove2.me/theorems/10bc9c57-c53c-52a1-9c1f-e342d833ef6c
-- title:
--   Split G: split At G holds
-- statement:
--   The Split G construction uses the split At G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresSplit.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresSplit.lean#L83-L100

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_49.hex_e8.Def_ReciprocityTheory_ReductiveGroups_PlaceCounting_RaySplA
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.SplitPrimeNormLemmas.SplitG
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.SplitPrimeNormLemmas.SplitG.splitAtG_holds (D : D7) : ∀ (A : UnitaryGroupInstance D) (v : HeightOneSpectrum (𝓞 A.I.F)),
    ((gD D : ℕ) : 𝓞 A.I.F) ∈ v.asIdeal →
    Nat.card {w : HeightOneSpectrum (𝓞 A.I.E) //
      w.asIdeal.comap (algebraMap (𝓞 A.I.F) (𝓞 A.I.E)) = v.asIdeal} = 2 := by sorry
