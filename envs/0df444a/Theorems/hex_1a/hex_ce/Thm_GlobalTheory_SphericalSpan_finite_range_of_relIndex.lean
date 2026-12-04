-- Prove2me | Theorems.hex_1a.hex_ce.Thm_GlobalTheory_SphericalSpan_finite_range_of_relIndex
-- name    : GlobalTheory.SphericalSpan.finite_range_of_relIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:16:44.603041+00:00
-- url     : https://prove2.me/theorems/1ace2ed1-511a-5fc0-a1c0-4a131ab72e4b
-- title:
--   Spherical Span: finite range of rel Index
-- statement:
--   The Spherical Span construction uses the finite range of rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L15-L24

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalEigenvectorGeneratesIrreducibleSubrepre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalSpan
variable {G V : Type} [Group G]

theorem GlobalTheory.SphericalSpan.finite_range_of_relIndex {X : Type} (H K : Subgroup G) (hne : H.relIndex K ≠ 0) (f : K → X)
    (hf : ∀ k h : K, (h : G) ∈ H → f (k * h) = f k) : (Set.range f).Finite := by sorry
