-- Prove2me | Theorems.hex_3e.hex_b7.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_pairing_mem_integers
-- name    : Formalism.MainNotions.BlochKatoDuality.Br.shear_pairing_mem_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:26.281875+00:00
-- url     : https://prove2.me/theorems/3eb7254e-c32d-5a7b-ae92-28de8071ca3a
-- title:
--   Br: shear pairing mem integers
-- statement:
--   The Br construction uses the shear pairing mem integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L902-L910
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L902-L910

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
omit [TopologicalSpace Qp] [IsTopologicalRing LL]

theorem Formalism.MainNotions.BlochKatoDuality.Br.shear_pairing_mem_integers {X U X' U' : GRep G Qp LL O} (PX : X.V →ₗ[LL] X'.V →ₗ[LL] LL)
    (PU : U.V →ₗ[LL] U'.V →ₗ[LL] LL) (Y : Submodule O X.V) (ψ : X.V →ₗ[LL] U.V)
    (ψt : U'.V →ₗ[LL] X'.V) (hψt : ∀ x f, PX x (ψt f) = PU (ψ x) f) (T' : Submodule O U'.V)
    (p : U'.V × X'.V) (hp : p ∈ shear T' (dualS PX Y) ψt) (y : X.V) (hy : y ∈ Y) :
    PX y p.2 - PU (ψ y) p.1 ∈ OL O LL := by sorry
