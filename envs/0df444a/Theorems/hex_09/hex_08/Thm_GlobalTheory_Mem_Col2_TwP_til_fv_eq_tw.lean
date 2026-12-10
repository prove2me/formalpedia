-- Prove2me | Theorems.hex_09.hex_08.Thm_GlobalTheory_Mem_Col2_TwP_til_fv_eq_tw
-- name    : GlobalTheory.Mem.Col2.TwP.til_fv_eq_tw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:07:40.449615+00:00
-- url     : https://prove2.me/theorems/0908d2a9-9986-5f8f-aac3-3e3691ad0955
-- title:
--   Tw P: til fv eq tw
-- statement:
--   The Tw P construction uses the til fv eq tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L168-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L168-L249

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1600000

theorem GlobalTheory.Mem.Col2.TwP.til_fv_eq_tw (hI : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (hg : gramN (I.rec7 l Z) B.R.m le_rfl = 1) (u : B.Word) (a : I.ι)
    {lat : (I.stp u a B.R.m).Cl → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)}
    (hsu : ∀ c, lat c = ((I.stp u a B.R.m).rep c).1.1.deco.1.L)
    {res : ∀ v : (I.atT l u a).vT, 𝓞 B.host.E →+* (I.atT l u a).Fv v}
    (L : LevelCompatibleLattices (D := I.rec7 l Z) (I.fm l u a) (B.T u) res B.R.m le_rfl lat) (hres : res = I.resT l u a)
    (hL : ∀ v c (z : LdG (I.rec7 l Z) B.R.m le_rfl (lat c)) (h : z.1 ∈ ((I.stp u a B.R.m).rep c).1.1.deco.1.N),
      L.pr v c z = Submodule.Quotient.mk ⟨z.1, h⟩)
    (v : (I.atT l u a).vT) (c : (I.stX a).Cl) (x : ↥(LdG (I.rec7 l Z) B.R.m le_rfl (lat ((I.fm l u a).til c))))
    (r : 𝓞 (I.rec7 l Z).host.E)
    (hr : (r : (I.rec7 l Z).host.E) = hform (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) B.R.m le_rfl) (z0v B X u)
      (((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))).1 *ᵥ x.1)) :
    (I.fm l u a).fv B.R.m v ((I.fm l u a).til c) (L.pr v _ x) = res v r := by sorry
