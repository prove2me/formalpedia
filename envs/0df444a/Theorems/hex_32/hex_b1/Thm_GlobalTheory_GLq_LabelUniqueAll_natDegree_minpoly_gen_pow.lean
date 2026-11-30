-- Prove2me | Theorems.hex_32.hex_b1.Thm_GlobalTheory_GLq_LabelUniqueAll_natDegree_minpoly_gen_pow
-- name    : GlobalTheory.GLq.LabelUniqueAll.natDegree_minpoly_gen_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:11.075277+00:00
-- url     : https://prove2.me/theorems/32b10e9c-b30d-56a3-9cc7-e044c1e2a7b0
-- title:
--   Label Unique All: nat Degree minpoly gen pow
-- statement:
--   The Label Unique All construction uses the nat Degree minpoly gen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspidalLabelPolynomialUniqueAllPrimes.lean#L53-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspidalLabelPolynomialUniqueAllPrimes.lean#L53-L101

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EsymmEqOfPsumEq
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspidalLabelPolynomialUniqueAllPrimes
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUniqueAll
open Finset
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.LabelUniqueAll.natDegree_minpoly_gen_pow (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ d) : (minpoly (ZMod g) (L.gen d ^ k)).natDegree = d := by sorry
