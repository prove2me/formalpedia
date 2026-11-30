-- Prove2me | Theorems.hex_13.hex_76.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_isCompact_tensorIntAlg
-- name    : GlobalTheory.LKTrip.LevelExists.isOpen_isCompact_tensorIntAlg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:09:58.59811+00:00
-- url     : https://prove2.me/theorems/1376e7b3-0637-42a6-a258-1918634ef57f
-- title:
--   Level Exists: is Open is Compact tensor Int Alg
-- statement:
--   The Level Exists construction uses the is Open is Compact tensor Int Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L122-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L122-L163

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.LKTrip.LevelExists.isOpen_isCompact_tensorIntAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (O : Subring R)
    (hOo : IsOpen (O : Set R)) (hOc : IsCompact (O : Set R)) :
    @IsOpen _ (moduleTopology R (R ⊗[ℚ] A)) (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) ∧
      @IsCompact _ (moduleTopology R (R ⊗[ℚ] A)) (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) := by sorry
