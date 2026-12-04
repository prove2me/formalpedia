-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Lift.isMov_of_mem_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:18.654911+00:00
-- url     : https://prove2.me/submissions/fe963d67-5135-44c3-b646-f9ac0cfb021e

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatGHat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Theorems.hex_33.hex_8b.Thm_GlobalTheory_OneMapRef_Lift_hatV_eq
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_OneMapRef_Lift_mulVec_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3f.hex_9a.Thm_GlobalTheory_LevelAction_finCong_of_mem_St
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_Member_LatMove_fin_mul
import Theorems.hex_41.hex_00.Thm_GlobalTheory_Member_LatMove_fin_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Lift
variable {D : D7}
namespace GlobalTheory.OneMapRef.Lift
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    (hβ : IsSDFrame V β Λ 1) {k : GA D V} (hk : Lev.finE V k ∈ St β) : GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt V k) Λ Λ := by
  have hk' : Lev.finE V k⁻¹ ∈ St β := by rw [map_inv]; exact inv_mem hk
  have h1 := mulVec_mem (GlobalTheory.LevelAction.finCong_of_mem_St hβ hk)
  have h2 := mulVec_mem (GlobalTheory.LevelAction.finCong_of_mem_St hβ hk')
  intro u
  rw [hatV_eq hβ]
  change _ ↔ ∃ u₀ ∈ _, u = (finHom V k).1 *ᵥ u₀
  constructor
  · intro hu
    exact ⟨_, h2 u hu, by rw [← GlobalTheory.Member.LatMove.fin_mul, mul_inv_cancel, GlobalTheory.Member.LatMove.fin_one]⟩
  · rintro ⟨u₀, h0, rfl⟩
    exact h1 u₀ h0
end GlobalTheory.OneMapRef.Lift
