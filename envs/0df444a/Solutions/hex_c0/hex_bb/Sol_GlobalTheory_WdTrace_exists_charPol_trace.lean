-- Prove2me | solution 1 for GlobalTheory.WdTrace.exists_charPol_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:40.54363+00:00
-- url     : https://prove2.me/submissions/94b8d2d4-fd9e-4f99-af7d-3e6b81c57e0f

import Mathlib
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Theorems.hex_b4.hex_54.Thm_GlobalTheory_WdTrace_trace_wdMat
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_01.hex_8b.Thm_GlobalTheory_WeilDeligne_IsFrobSS_charpoly_eq
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_WeilDeligne_charpoly_toEndC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WdTrace
open Polynomial IsNilpotent
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.WdTrace
theorem _root_.solution {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL n (Qbar l)} {x : WD h}
    (hx : IsWDOf ι r x) (g : Weil h) : ∃ M : Matrix n n (Qbar l),
      x.charPol g = M.charpoly.map ι.toRingHom ∧
        M.trace = (r (g : G E Ω) : Matrix n n (Qbar l)).trace := by
  obtain ⟨t, ht, φ, hφ, N, b, hN, hb, rfl⟩ := hx
  exact ⟨wdMat t hφ r N g, by rw [WD.charPol_mk, hb.charpoly_eq, charpoly_toEndC],
    trace_wdMat ht hN hφ g⟩
end GlobalTheory.WdTrace
