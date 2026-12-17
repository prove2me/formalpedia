-- Prove2me | Theorems.hex_35.hex_db.Thm_SheetDecomposition_pieces_of
-- name    : SheetDecomposition.pieces_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:17.166144+00:00
-- url     : https://prove2.me/theorems/35dba9a8-bfa3-55de-add1-e16fd07d67ee
-- title:
--   Sheet Decomposition: pieces of
-- statement:
--   The Sheet Decomposition construction uses the pieces of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PiecesOf.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PiecesOf.lean#L61-L65

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l} {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {Or : CptOrigin Y S₀ Dc Hd}
  {B : BaseUnif Y Or.sm Dc.j Dc.j' Dc.n} {FF : Fin B.np → Set (Fin Dc.n → ℂ)} {d : Fin B.np → ℕ} (Z : Sheets Or B FF d)
variable (Or)

theorem SheetDecomposition.pieces_of (h1 : HolNull) (h2 : ChartMeets) (h3 : RootBranches) (h4 : CoverRoots) (h5 : LocInj) (h6 : BaseUnifEx)
    (hG : Top.Given) : Nonempty (Pieces Or) := by sorry
