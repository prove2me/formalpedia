-- Prove2me | Theorems.hex_0a.hex_68.Thm_UpperTheory_GalN_V_win_algSat
-- name    : UpperTheory.GalN.V.win_algSat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:31.716007+00:00
-- url     : https://prove2.me/theorems/0a68b93f-36fc-5806-b670-748280c69a4a
-- title:
--   V: win alg Sat
-- statement:
--   The V construction uses the win alg Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L47-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L47-L77

import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_07.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterRealExponentEqZeroIffIsUnitary
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentUnitarisableTwist
import Definitions.hex_f1.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WinSat
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model UpperTheory.V.Af
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}

theorem UpperTheory.GalN.V.win_algSat (hn : 1 ≤ n) (π : CuspSub K n) (m : Fin n → ℤ) (wt : ℤ) (hwt : ∀ i, m i + m i.rev = wt)
    (hm : ∀ τ, π.HasInfChar τ (infOf m)) {w : HeightOneSpectrum (𝓞 K)} {B : Multiset ℂˣ} (hB : (CG.mk π).HasSat w B) :
    Win (normV w) (-(wt : ℝ)) (algSat n (normV w) B) := by sorry
