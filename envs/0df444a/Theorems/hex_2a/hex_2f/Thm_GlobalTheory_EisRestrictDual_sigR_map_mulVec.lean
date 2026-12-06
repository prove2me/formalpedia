-- Prove2me | Theorems.hex_2a.hex_2f.Thm_GlobalTheory_EisRestrictDual_sigR_map_mulVec
-- name    : GlobalTheory.EisRestrictDual.sigR_map_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:01:34.164427+00:00
-- url     : https://prove2.me/theorems/2a2ffcaf-4ed0-51e7-b704-b3675959e2df
-- title:
--   Eis Restrict Dual: sig R map mul Vec
-- statement:
--   The Eis Restrict Dual construction uses the sig R map mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L24-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)

theorem GlobalTheory.EisRestrictDual.sigR_map_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) E) (y : Fin b → R ⊗[F] E) :
    (fun i => sigR R σ ((A.map (inclR R) *ᵥ y) i)) =
      (fun k => sigR R σ (y k)) ᵥ* (Formalism.UG.cT (σ : E →+* E) A).map (inclR R) := by sorry
