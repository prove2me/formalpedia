-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.locW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:54.056615+00:00
-- url     : https://prove2.me/submissions/e5a02711-aaaf-4b88-a351-182591940cb1

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_43.hex_89.Thm_GlobalTheory_Mem_Col2_TC_StepZero_locW_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution {LL : Type} [Field LL] [NumberField LL] (Pl : Rows.Places LL) (w : Pl.Pl) {V V' : Type} [AddCommGroup V] [Module LL V]
    [Module (𝓞 LL) V] [IsScalarTower (𝓞 LL) LL V] [AddCommGroup V'] [Module LL V'] [Module (𝓞 LL) V'] [IsScalarTower (𝓞 LL) LL V']
    (g : V ≃ₗ[LL] V') (M : Submodule (𝓞 LL) V) (M' : Submodule (𝓞 LL) V') (hg : ∀ x, g x ∈ M' ↔ x ∈ M) (x : V) :
    g x ∈ locW Pl w M' ↔ x ∈ locW Pl w M := by
  constructor
  · intro h
    have := locW_of_map Pl w g.symm M' M (fun y hy => (hg _).1 (by rwa [LinearEquiv.apply_symm_apply])) _ h
    rwa [LinearEquiv.symm_apply_apply] at this
  · exact locW_of_map Pl w g M M' (fun y hy => (hg y).2 hy) x
end GlobalTheory.Mem.Col2.TC.StepZero
