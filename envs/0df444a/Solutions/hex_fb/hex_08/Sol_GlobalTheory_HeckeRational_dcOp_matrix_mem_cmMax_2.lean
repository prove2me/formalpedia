-- Prove2me | solution 2 for GlobalTheory.HeckeRational.dcOp_matrix_mem_cmMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:52.412597+00:00
-- url     : https://prove2.me/submissions/e7f5d994-e3a1-4cac-a4b2-d51d3474b018

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Theorems.hex_8c.hex_69.Thm_GlobalTheory_HeckeRational_levEnv_chi_pow
import Theorems.hex_23.hex_80.Thm_GlobalTheory_HeckeRational_action_rational
import Theorems.hex_45.hex_8c.Thm_GlobalTheory_classPres_dcOp_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeRational
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.HeckeRational
theorem _root_.solution (V : TH.HSp D) (C : CoefDat D V) (β : GL (Fin V.rank) (Lev.EAf D))
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) {S : CSD D.what₂.LL}
    (P : ClassPres (ratF V) S D.what₂.embLL C.ρ (levEnv V β L).J (levEnv V β L).χ) {lam : D.what₂.Tau → DomWeight V.rank}
    {c0 : VV D.what₂.LL lam →ₛₗ[D.what₂.embLL] C.W} {pair nab del}
    {rho : GL (Fin V.rank) D.host.E →* Module.End D.what₂.LL (VV D.what₂.LL lam)}
    (hP : CoefTie V C P lam c0 pair nab del) (hM : CoefMapTie V C c0 rho)
    (hrho : ∀ g i j, (bVV D.what₂.LL lam).repr (rho g (bVV D.what₂.LL lam j)) i ∈ cmMax D.what₂.LL)
    (B : Finset (Gf V)) (T : Module.End D.what₂.LL S.Forms)
    (hT : ∀ f : S.Forms, P.ext ((T f : S.Forms) : S.Cl → S.V) = dcOp B (P.ext (f : S.Cl → S.V))) :
    S.HasRatBasis ∧ ∀ a b, LinearMap.toMatrix S.basis S.basis T a b ∈ cmMax D.what₂.LL :=
  GlobalTheory.classPres_dcOp_rat (ratF V) S D.what₂.embLL C.ρ _ _ P B T D.starLL_cx (levEnv_chi_pow V β L)
    (action_rational V C P hP hM hrho) hT
end GlobalTheory.HeckeRational
