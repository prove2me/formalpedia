-- Prove2me | solution 1 for GlobalTheory.AntiCycRead.quo_of_isDetRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:00.58486+00:00
-- url     : https://prove2.me/submissions/1c452183-e888-41d0-b2c9-b53c7253e4e6

import Mathlib
import Definitions.hex_66.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_IntegralSeries
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasis
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRoots
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_00.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNthRootIdeleFinitePartOne
import Definitions.hex_0d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_Hilbert90FiniteIdelesCongruence
import Definitions.hex_58.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMulConjEqOfUnitary
import Definitions.hex_f5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistHeckeCharacter
import Theorems.hex_96.hex_33.Thm_GlobalTheory_AntiCycRead_quo_eq_of
import Theorems.hex_34.hex_a5.Thm_GlobalTheory_DetRootChar_finPart_det
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_DetRootChar_finPart_sigR
import Theorems.hex_c7.hex_eb.Thm_GlobalTheory_DetRootCong_finPart_sigR
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AntiCycRead
variable (D : D7)
namespace GlobalTheory.AntiCycRead
theorem _root_.solution (W : HSp D) (g : GA D W) (x : (AE D)ˣ) (hx : IsDetRoot W g x) :
    quo D x = Matrix.GeneralLinearGroup.det (finHom W g) := by
  apply quo_eq_of
  have hdet : ((Matrix.GeneralLinearGroup.det (finHom W g) : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ) :
      Af D.host.F ⊗[D.host.F] D.host.E) = finPart D (matHom W g).1.det :=
    (GlobalTheory.DetRootChar.finPart_det D W g).symm
  rw [hdet, ← GlobalTheory.DetRootChar.finPart_sigR, ← RingHom.map_mul]
  exact (congrArg _ hx).symm
end GlobalTheory.AntiCycRead
