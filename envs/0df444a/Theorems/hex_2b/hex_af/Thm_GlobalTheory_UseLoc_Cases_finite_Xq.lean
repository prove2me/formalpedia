-- Prove2me | Theorems.hex_2b.hex_af.Thm_GlobalTheory_UseLoc_Cases_finite_Xq
-- name    : GlobalTheory.UseLoc.Cases.finite_Xq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:34:40.281812+00:00
-- url     : https://prove2.me/theorems/2bafbcbc-2704-5f57-a5ed-9685c4031dec
-- title:
--   Cases: finite Xq
-- statement:
--   The Cases construction uses the finite Xq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLambdaPowerTorsionFieldModInt.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLambdaPowerTorsionFieldModInt.lean#L11-L45

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_cf.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLambdaPowerTorsionFieldModInt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases

theorem GlobalTheory.UseLoc.Cases.finite_Xq {l : ℕ} [Fact l.Prime] (LL : FinExt l) (lam : ↥(OL LL)) (hlam : Irreducible lam) (a : ℕ) :
    Finite ↥(Xq ↥LL.1 lam a) := by sorry
