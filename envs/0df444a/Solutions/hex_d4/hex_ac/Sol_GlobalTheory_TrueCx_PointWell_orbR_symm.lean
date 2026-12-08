-- Prove2me | solution 1 for GlobalTheory.TrueCx.PointWell.orbR_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:30:21.599119+00:00
-- url     : https://prove2.me/submissions/01849c6f-3af7-45a9-aecc-0d3447d1e233

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Theorems.hex_50.hex_24.Thm_GlobalTheory_TrueCx_PointWell_moeb_mul
import Theorems.hex_07.hex_bc.Thm_GlobalTheory_TrueCx_PointWell_moeb_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_66.hex_56.Thm_GlobalTheory_HodgeDomain_kapQ_isUnit
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.PointWell
open Formalism.L2.PjFree ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TrueCx.PointWell
theorem _root_.solution {ι : Type} [Fintype ι] {p q : ℕ} {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (hΓ : Γ ≤ UpqI ι p q)
    {z z' : DomI ι p q} (h : orbR Γ z z') : orbR Γ z' z := by
  obtain ⟨γ, hγ, e⟩ := h
  refine ⟨γ⁻¹, Γ.inv_mem hγ, ?_⟩
  rw [← e]
  funext t
  have hu := kapQ_isUnit (hΓ hγ t trivial) (z.2 t)
  show moeb (γ t)⁻¹.1 (moeb (γ t).1 (z.1 t)) = _
  rw [moeb_mul _ _ _ hu, Units.inv_mul, moeb_one]
end GlobalTheory.TrueCx.PointWell
