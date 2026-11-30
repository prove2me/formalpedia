-- Prove2me | solution 1 for GlobalTheory.CMVal.PicFin.mem_intR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:59:28.694132+00:00
-- url     : https://prove2.me/submissions/bbcb77f8-89be-419c-b0d2-59011808a492

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_10.hex_bd.Thm_GlobalTheory_Idele_smul_eq_self_iff
import Theorems.hex_e3.hex_a3.Thm_GlobalTheory_Idele_smul_one_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.PicFin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.PicFin
theorem _root_.solution {u : (Af E)ˣ} (h : GlobalTheory.Idele.idealOf u = 1) : (u : Af E) ∈ intR E := fun v => by
  have h1 := (GlobalTheory.Idele.smul_eq_self_iff u (I := 1) one_ne_zero).1 (by rw [GlobalTheory.Idele.smul_one_eq, h]) v
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h1.le
end GlobalTheory.CMVal.PicFin
