-- Prove2me | solution 1 for GlobalTheory.InertNbr.idemOf_finSw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:35:53.129608+00:00
-- url     : https://prove2.me/submissions/e84a0384-83e2-48fc-9fb2-7de6aa37ae62

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
import Definitions.hex_2f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulIdem
import Definitions.hex_ed.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMulIntAway
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasing
import Definitions.hex_a2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryElementaryDivisorsInertPrime
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslates
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_dd.Thm_GlobalTheory_HeckeDual_idem_of_isPrimeIdem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_1e.hex_fe.Thm_GlobalTheory_LevSplit_finSw_incA
import Theorems.hex_d4.hex_73.Thm_GlobalTheory_SphLabelOps_tie_of_isPrimeIdem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
namespace GlobalTheory.InertNbr
theorem _root_.solution (hP : IsPrimeIdem Q e e) : IdemOf D.host.F Q (finSw D e) := by
  refine ⟨?_, fun x hx => (GlobalTheory.SphLabelOps.tie_of_isPrimeIdem hP x hx).trans (not_congr ?_)⟩
  · rw [← RingHom.map_mul, (GlobalTheory.HeckeDual.idem_of_isPrimeIdem hP).1]
  · refine (mem_intAE_iff _).trans ?_
    rw [show swapAE D (finPart D (e * incA D ((x : D.host.E)⁻¹))) = finSw D (e * incA D ((x : D.host.E)⁻¹)) from rfl,
      RingHom.map_mul, finSw_incA]
end GlobalTheory.InertNbr
