-- Prove2me | solution 1 for UpperTheory.V.Tower.isTower_of_xRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:15.441681+00:00
-- url     : https://prove2.me/submissions/3cdcd3b8-fb66-49a1-83fc-7079855ca46f

import Mathlib
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr
import Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
import Definitions.hex_ce.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerUniq
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerGen
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Definitions.hex_83.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_Imports
import Definitions.hex_f6.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ShaDGen
import Definitions.hex_5c.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenGal
import Definitions.hex_a8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
import Definitions.hex_55.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
import Definitions.hex_38.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankXRk
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Theorems.hex_4b.hex_fa.Thm_UpperTheory_V_Tower_isTower_iff
import Theorems.hex_e1.hex_00.Thm_UpperTheory_V_Tower_rankBase
import Theorems.hex_bb.hex_2b.Thm_UpperTheory_V_Tower_rankXRk
import Theorems.hex_6d.hex_23.Thm_UpperTheory_V_Two_XRk_of_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Tower
variable {l : ℕ} [Fact l.Prime] {L₀ : Type} [Field L₀] [NumberField L₀] {Ω : Type} [Field Ω] [Algebra L₀ Ω] [IsAlgClosure L₀ Ω]
namespace UpperTheory.V.Tower
theorem _root_.solution (k : Type) [Field k] [NumberField k] [Algebra k L₀] [Algebra k Ω] [IsScalarTower k L₀ Ω]
    [IsAlgClosure k Ω] (hμ : HasMuQ l L₀) {R : ℕ} (hR : 1 ≤ R) {U : Subgroup (G k Ω)}
    (hU : cycU l U = cycU l (galOf k L₀ Ω)) (h : Two.XRk l 1 (cycU l U) R) : IsTower l L₀ R :=
  (isTower_iff l L₀ R).2 ⟨hμ, hR, by
    rw [← rankBase.1 k L₀ Ω l l U hU]
    exact (rankXRk k Ω l l U R).2 (h.of_one l)⟩
end UpperTheory.V.Tower
