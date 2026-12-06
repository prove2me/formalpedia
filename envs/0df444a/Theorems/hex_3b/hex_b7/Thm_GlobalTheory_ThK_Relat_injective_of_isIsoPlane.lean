-- Prove2me | Theorems.hex_3b.hex_b7.Thm_GlobalTheory_ThK_Relat_injective_of_isIsoPlane
-- name    : GlobalTheory.ThK.Relat.injective_of_isIsoPlane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:17.506913+00:00
-- url     : https://prove2.me/theorems/3bb76069-37f3-5d2a-9160-996a4e0cb2a3
-- title:
--   Relat: injective of is Iso Plane
-- statement:
--   The Relat construction uses the injective of is Iso Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneComplementIdeal.lean#L166-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneComplementIdeal.lean#L166-L185

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_f4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinates
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Relat
open GlobalTheory.PlaneSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.Relat.injective_of_isIsoPlane {B : Base F E} (hCM : IsCMExt F E σ) {m m₁ : ℕ} {P : Plane E m m₁} {Y : Spc F E m}
    {Y₁ : Spc F E m₁} (h : IsIsoPlane σ B P Y Y₁) : Function.Injective P.ι.mulVec := by sorry
