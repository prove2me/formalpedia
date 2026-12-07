-- Prove2me | Theorems.hex_10.hex_c2.Thm_GlobalTheory_SuppDen_exists_denom
-- name    : GlobalTheory.SuppDen.exists_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:41.633648+00:00
-- url     : https://prove2.me/theorems/10c211be-44d9-5f82-8d14-9814a427552a
-- title:
--   Supp Den: exists denom
-- statement:
--   The Supp Den construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSupportBoundedDenominators.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSupportBoundedDenominators.lean#L56-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_23.hex_de.Thm_GlobalTheory_AdelicApprox_exists_denom
import Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_27.hex_65.Thm_GlobalTheory_ThetaStab_exists_denom
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.SuppDen
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SuppDen.exists_denom (a : FiniteAdeleRing (𝓞 F) F) :
    ∃ d : ℕ, 0 < d ∧ ∀ v : HeightOneSpectrum (𝓞 F), ‖(d : v.adicCompletion F) * a v‖ ≤ 1 := by sorry
