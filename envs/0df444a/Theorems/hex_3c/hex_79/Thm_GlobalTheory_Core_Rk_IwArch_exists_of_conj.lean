-- Prove2me | Theorems.hex_3c.hex_79.Thm_GlobalTheory_Core_Rk_IwArch_exists_of_conj
-- name    : GlobalTheory.Core.Rk.IwArch.exists_of_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:31:41.904484+00:00
-- url     : https://prove2.me/theorems/3c791a8b-e0e0-51ed-8799-62b8b5dd88a1
-- title:
--   Iw Arch: exists of conj
-- statement:
--   The Iw Arch construction uses the exists of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceRealPlace.lean#L145-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceRealPlace.lean#L145-L160

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Matrix Formalism.UG GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwArch
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.Core.Rk.IwArch.exists_of_conj (σ : A →+* A) (e : n ⊕ n ≃ ι) {Q : Matrix ι ι A} (C : GL ι A)
    (hC : cT σ C.1 * Q * C.1 = dblGram e (1 : Matrix n n A)) (hCd : C ∈ stabGL (diagSub A e))
    (hcore : ∀ G ∈ UJ σ (dblGram e (1 : Matrix n n A)),
      ∃ K ∈ UJ σ (dblGram e (1 : Matrix n n A)), K ∈ UJ σ (1 : Matrix ι ι A) ∧ G * K⁻¹ ∈ stabGL (diagSub A e))
    (g : GL ι A) (hg : g ∈ UJ σ Q) :
    ∃ k ∈ UJ σ Q, C⁻¹ * k * C ∈ UJ σ (1 : Matrix ι ι A) ∧ g * k⁻¹ ∈ stabGL (diagSub A e) := by sorry
