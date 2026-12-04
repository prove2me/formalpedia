-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.mk_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:04:07.384739+00:00
-- url     : https://prove2.me/submissions/0c51ca0d-9556-4deb-9bd4-441d75a49efb

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_dd.hex_f5.Thm_Formalism_L2_SG_Pf_SatGramActL_dcrel_act
import Theorems.hex_fe.hex_f4.Thm_Formalism_L2_SG_TermDef_const_of_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {Λ : Submodule (𝓞 E) S.V}
  {r : ℕ} {T T' : E} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution {β : S.V ≃ₗ[E] S.V} (hβ : β ∈ Saturated.AutF Λ F)
    (hP : ∀ x : Carrier P, P (Saturated.act ⟨β, hβ⟩ x.1)) {x y : Carrier P} (h : mk Λ F P x = mk Λ F P y) :
    mk Λ F P ⟨Saturated.act ⟨β, hβ⟩ x.1, hP x⟩ = mk Λ F P ⟨Saturated.act ⟨β, hβ⟩ y.1, hP y⟩ :=
  const_of_mk (fun z : Carrier P => mk Λ F P ⟨Saturated.act ⟨β, hβ⟩ z.1, hP z⟩)
    (fun a b hab => Quot.sound (dcrel_act hβ hab)) h
end Formalism.L2.SG.Pf.SatGramActL
