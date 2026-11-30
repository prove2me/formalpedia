-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.rowRepExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:48.444836+00:00
-- url     : https://prove2.me/submissions/d31d1423-5f60-451b-b595-99e941cc7109

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Theorems.hex_dd.hex_1a.Thm_Formalism_IndefR_principalLevelFrame_rowRep_spec
import Theorems.hex_10.hex_b1.Thm_Formalism_IndefR_principalLevelFrame_rowRep_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHost'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {M : Mult.DSModel V Sp} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)}
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (P : RowPsi V n) (hc : CongConj D.host.E n) (hl : LevOK P J χ) (hS : HeckeScalar P J χ Sb) :
    RowRepExists θ P M J χ Sb e := by
  exact ⟨rowRep P hc hl, fun c c' h => rowRep_inj P hc hl hS c c' h, rowRep_spec P hc hl⟩
end Formalism.IndefR.principalLevelFrame
