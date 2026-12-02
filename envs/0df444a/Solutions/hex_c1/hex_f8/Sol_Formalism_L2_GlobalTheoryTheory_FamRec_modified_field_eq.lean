-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.modified_field_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:45:36.366491+00:00
-- url     : https://prove2.me/submissions/f19072ef-0006-462f-885d-93dc2b8fbbfe

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_6f.hex_d9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_b
import Theorems.hex_ac.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_a
import Theorems.hex_d2.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_bp
import Theorems.hex_85.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_L
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_base_bound_eq
import Theorems.hex_c0.hex_3a.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_Nc_eq__1d8dc6359ac4
import Theorems.hex_1f.hex_ce.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_ident
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_e0.hex_79.Thm_Formalism_MainNotions_Lnk_Mod_ident


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : ModFieldEq := by
  intro eps Fm x M A ell N CH etaB eB hx hl hT
  exact
  { x := rfl
    ε := rfl
    a := sc_a M hx
    b := sc_b M hx
    b' := sc_bp M hx
    k := rfl
    L := sc_L M hx
    La := rfl
    B0 := base_bound_eq M hx
    Nc := Nc_eq' M hx
    gam := rfl
    LpL := hl
    v := rfl
    lg := rfl
    aT := fun τ => (M.ident N CH etaB eB (etaM M A CH) (eM M A) ell hl).1 τ
    w := fun u0 j ρ => by
      show M.w u0 j (M.eP ρ).1 = M.w u0 j (LChain2.ePhi (LChain2.ePhi.symm (M.eP ρ))).1
      rw [Equiv.apply_symm_apply]
    d := fun u0 u => ((hT u0).1 u).1.symm
    T := fun u0 u => ((hT u0).1 u).2.1.symm
    muN := fun u0 u => ((hT u0).1 u).2.2.1.symm
    muMaxN := fun u0 u => ((hT u0).1 u).2.2.2.1.symm
    h := fun u0 u => ((hT u0).1 u).2.2.2.2.1.symm
    muM := fun u0 u => ((hT u0).1 u).2.2.2.2.2.1.symm
    muMaxM := fun u0 u => ((hT u0).1 u).2.2.2.2.2.2.1.symm
    EeJ := fun u0 u j => (((hT u0).1 u).2.2.2.2.2.2.2 j).symm
    muCC := fun u0 => (hT u0).2.1.symm
    muMinCC := fun u0 => (hT u0).2.2.1.symm
    Fo := fun u0 => (hT u0).2.2.2.1.symm
    Ga := fun u0 => (hT u0).2.2.2.2.1.symm
    Ta := fun u0 => (hT u0).2.2.2.2.2.1.symm
    ASK := fun _ => rfl
    IO := fun u0 => (hT u0).2.2.2.2.2.2.1.symm
    HH := fun _ => by
      show x ^ CH * (Fm.L x M.i0).sc.b = x ^ CH * bTx x eps
      rw [sc_b M hx]
    del := fun u0 => (hT u0).2.2.2.2.2.2.2.symm
    η := fun _ => rfl
    e := fun _ => rfl
    delBar := rfl
    etaBar := rfl
    eBar := rfl }
end Formalism.L2.GlobalTheoryTheory.FamRec
