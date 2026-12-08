-- Prove2me | solution 1 for GlobalTheory.LocBesChar.psiE_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:19:48.384873+00:00
-- url     : https://prove2.me/submissions/dc9ac25b-37f9-407e-8671-b0f0dd77ffdf

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Theorems.hex_9c.hex_94.Thm_P2M_GlobalTheory_LocBesChar_psiE___f69c16891334
import Theorems.hex_5a.hex_37.Thm_GlobalTheory_LocBesChar_psiE_cA
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_MixPer_psiE_add
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBesChar
open GlobalTheory.LocFrame (hA hQ besselAuxiliaryVectors IsHermitianAuxiliaryVectorSystem ent colN)
open Finset (range)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace GlobalTheory.LocBesChar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {ψk : AddChar k Circle} (h : p.IsChar ψ ψk) {u : AE D}
    (hu : (p.e + cA D p.e) * u = u) : psiE ψ u = ψk ((p.π u + p.π (cA D u)) / p.xi) := by
  have e : u = p.ι (p.π u) + cA D (p.ι (p.π (cA D u))) := by
    rw [p.ι_π, p.ι_π, RingHom.map_mul, GlobalTheory.DualPairCheck.cA_cA, ← add_mul, hu]
  conv_lhs => rw [e]
  rw [psiE_add, psiE_cA, psiE_ι p h, psiE_ι p h, add_div, AddChar.map_add_eq_mul, Circle.coe_mul]
end GlobalTheory.LocBesChar
