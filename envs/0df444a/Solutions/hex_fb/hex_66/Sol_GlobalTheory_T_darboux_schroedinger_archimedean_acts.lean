-- Prove2me | solution 1 for GlobalTheory.T.darboux_schroedinger_archimedean_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:24.129063+00:00
-- url     : https://prove2.me/submissions/441c5f3f-0c1e-400f-a2cf-e9a5941ec7ad

import Mathlib
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActs
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActsStatement
import Theorems.hex_f4.hex_49.Thm_GlobalTheory_ArchSch_darboux_rho_acts_sch
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {V : Type} [AddCommGroup V] [Module (AF F) V]
    {B : V → V → AF F} (d : Darboux B κ) (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ z : V, At (evI F) z →
    ∀ f g : SInf F κ, ⇑g = sch (trP F κ) (arch F (d.e z).1) (arch F (d.e z).2) ⇑f → Acts (evI F) (d.rho ψ z) ⇑f ⇑g := by
  first | exact @GlobalTheory.ArchSch.darboux_rho_acts_sch | exact GlobalTheory.ArchSch.darboux_rho_acts_sch | (intros; apply GlobalTheory.ArchSch.darboux_rho_acts_sch <;> assumption)
end _root_.GlobalTheory.T
