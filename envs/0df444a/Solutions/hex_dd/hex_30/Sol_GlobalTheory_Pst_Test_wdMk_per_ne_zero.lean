-- Prove2me | solution 1 for GlobalTheory.Pst.Test.wdMk_per_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:27.317497+00:00
-- url     : https://prove2.me/submissions/b0fb893e-0b35-4a62-b625-41c383702dfb

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdPstCycRepNeTrivWD
import Theorems.hex_f9.hex_6d.Thm_GlobalTheory_Pst_Test_per_ne_zero
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_Pst_Test_phiD_pow_per
import Theorems.hex_07.hex_1d.Thm_GlobalTheory_PstFaithful_eq_zero_of_wdMk_phiD_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.Test
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
namespace GlobalTheory.Pst.Test
theorem _root_.solution (K LL : FinExt l) : wdMk P ι _ (per P K LL) ≠ 0 := fun h0 =>
  per_ne_zero P K LL (GlobalTheory.PstFaithful.eq_zero_of_wdMk_phiD_pow l P ι K LL _ _ _ fun n => by rw [phiD_pow_per, wdMk_smul, h0, smul_zero])
end GlobalTheory.Pst.Test
