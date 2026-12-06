-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.exp_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:00.186754+00:00
-- url     : https://prove2.me/submissions/337e0b0d-db03-4ca3-8ff2-cb2c96a477b3

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_97.hex_64.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_exp_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2f.hex_fd.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_mul_of_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution {κ : GL (Fin n) F} (hκ : κ ∈ GLnLocal.integralGL F n) :
    Iwasawa.iwasawaExponent F n κ = 0 := by
  have := Iwasawa.iwasawaExponent_mul_of_mem_integralGL F n 1 hκ
  rw [one_mul, exp_one] at this
  exact this
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
