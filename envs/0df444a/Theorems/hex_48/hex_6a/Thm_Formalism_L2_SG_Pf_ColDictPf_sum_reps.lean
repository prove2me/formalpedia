-- Prove2me | Theorems.hex_48.hex_6a.Thm_Formalism_L2_SG_Pf_ColDictPf_sum_reps
-- name    : Formalism.L2.SG.Pf.ColDictPf.sum_reps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:36:20.672066+00:00
-- url     : https://prove2.me/theorems/486a1f96-8c76-5792-8fcc-57a9f23bbe76
-- title:
--   Col Dict Pf: sum reps
-- statement:
--   The Col Dict Pf construction uses the sum reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ColDictPf.lean#L215-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ColDictPf.lean#L215-L225

import Mathlib
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValC
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace TensorProduct ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.ColDict
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter)

theorem Formalism.L2.SG.Pf.ColDictPf.sum_reps {ι ι' : Type} [Fintype ι] [Fintype ι'] (s : ι → Hfin X u) (s' : ι' → Hfin X u)
    (K : Subgroup (Hfin X u))
    (hs : ∀ h, ∃! i, ∃ (γ : Gam X u) (κ : K), h = iotaF X u γ * s i * (κ : Hfin X u))
    (hs' : ∀ h, ∃! i, ∃ (γ : Gam X u) (κ : K), h = iotaF X u γ * s' i * (κ : Hfin X u))
    (Q : Hfin X u → ℂ) (hQ : ∀ (γ : Gam X u) (h : Hfin X u) (κ : K), Q (iotaF X u γ * h * (κ : Hfin X u)) = Q h) :
    ∑ i, Q (s i) = ∑ i', Q (s' i') := by sorry
