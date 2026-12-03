-- Prove2me | Theorems.hex_38.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:26:07.223075+00:00
-- url     : https://prove2.me/theorems/3869f10f-9c65-5144-a193-2248dee5a68f
-- title:
--   P2 M Ground Theory Heights  Heights Targets Ample Count Along Multiples top nonpos dfe529704a2e: P2 M Ground Theory Heights  Heights Targets Ample Count Along Multiples top nonpos dfe529704a2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Ample Count Along Multiples top nonpos dfe529704a2e construction uses the P2 M Ground Theory Heights  Heights Targets Ample Count Along Multiples top nonpos dfe529704a2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PAmpleCountAlongMultiplesX.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PAmpleCountAlongMultiplesX.lean#L22-L43

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_21.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
import Definitions.hex_69.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAmpleCountAlongMultiplesX
import Theorems.hex_a6.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e (hBig : NefBigCountAlongMultiples.Statement) (hPk : PackingStatement)
    (hN : ShiftNefBig.Statement) (hV : ShiftVolumeBound.Statement) (hI : ShiftIntersectionPolynomial.Statement)
    (hG : ShiftDegreePolynomial.Statement)
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {D : ℕ} {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {P0 : Ideal (MRing ι)}
    {II : IntersectionSystem} (hD : 1 ≤ D) (hII : IsIntersectionSystem II)
    (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y) (hP0 : P0 ≤ mCoordIdeal y)
    (hs : IsSemipositiveRel P0 (mCoordIdeal y) A) (hnef : NefOnFibres (mCoordIdeal y) A.a)
    (hc : IsConjInvariantH A) (hdeg : genDeg (mCoordIdeal y) D A.a ≤ 0) :
    II K ι (mCoordIdeal y) (D + 1) (fun _ => A) ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«AmpleCountAlongMultiples».«top_nonpos» := P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e
