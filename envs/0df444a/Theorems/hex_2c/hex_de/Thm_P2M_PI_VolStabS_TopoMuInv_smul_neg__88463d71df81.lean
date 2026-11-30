-- Prove2me | Theorems.hex_2c.hex_de.Thm_P2M_PI_VolStabS_TopoMuInv_smul_neg__88463d71df81
-- name    : P2M_PI_VolStabS_TopoMuInv_smul_neg__88463d71df81
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:58.722787+00:00
-- url     : https://prove2.me/theorems/2cde7955-ef6e-5bfa-8821-483d214e705e
-- title:
--   P2 M PI Vol Stab S Topo Mu Inv smul neg  88463d71df81: P2 M PI Vol Stab S Topo Mu Inv smul neg  88463d71df81
-- statement:
--   The P2 M PI Vol Stab S Topo Mu Inv smul neg  88463d71df81 construction uses the P2 M PI Vol Stab S Topo Mu Inv smul neg  88463d71df81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoMuInv.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoMuInv.lean#L31-L34

import Mathlib
import Definitions.hex_5b.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoFibInv
import Definitions.hex_a9.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMuInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.TopoMuInv
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [SecondCountableTopology R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem P2M_PI_VolStabS_TopoMuInv_smul_neg__88463d71df81 (h : HA R σ J) {n : ℕ} (X : Fin n → Fin M → R ⊗[F] E) :
    h • (-X) = -(h • X) := by sorry

alias «PI».«VolStabS».«TopoMuInv».«smul_neg'» := P2M_PI_VolStabS_TopoMuInv_smul_neg__88463d71df81
