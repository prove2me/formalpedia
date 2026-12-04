-- Prove2me | solution 1 for GlobalTheory.SplitAdelic.compAt_entries_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:26.385598+00:00
-- url     : https://prove2.me/submissions/6ccdf08f-7f47-456b-8984-14e4f8735a9b

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Theorems.hex_b2.hex_97.Thm_GlobalTheory_SplitAdelic_compAt_eq_zero_of_proj
import Theorems.hex_af.hex_b5.Thm_GlobalTheory_SplitAdelic_loc_apply
import Theorems.hex_90.hex_6b.Thm_GlobalTheory_SplitAdelic_conj_entry
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.SplitAdelic
open TensorProduct GlobalTheory.InertUmax GlobalTheory.SplitLift
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitAdelic
theorem _root_.solution (s : SplitPlace L) {n : ℕ} (x g : GAf L n) (h : s.loc n x = s.loc n g)
    (i j : Fin n) :
    compAt L s.v (((x : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) i j) =
      compAt L s.v (((g : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) i j) := by
  rw [← sub_eq_zero, ← map_sub]
  apply compAt_eq_zero_of_proj
  · rw [map_sub, sub_eq_zero, ← loc_apply, ← loc_apply, h]
  · have hinv : s.loc n x⁻¹ = s.loc n g⁻¹ := by rw [map_inv, map_inv, h]
    rw [map_sub, map_sub, sub_eq_zero, conj_entry, conj_entry, ← loc_apply, ← loc_apply, hinv]
end GlobalTheory.SplitAdelic
