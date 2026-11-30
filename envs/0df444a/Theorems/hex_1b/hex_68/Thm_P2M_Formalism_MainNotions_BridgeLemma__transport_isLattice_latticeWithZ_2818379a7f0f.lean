-- Prove2me | Theorems.hex_1b.hex_68.Thm_P2M_Formalism_MainNotions_BridgeLemma__transport_isLattice_latticeWithZ_2818379a7f0f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__transport_isLattice_latticeWithZ_2818379a7f0f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:00:08.242053+00:00
-- url     : https://prove2.me/theorems/1b687336-57a7-5376-ac45-a03ca33c1850
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  transport is Lattice lattice With Z 2818379a7f0f: P2 M Formalism Main Notions Bridge Lemma  transport is Lattice lattice With Z 2818379a7f0f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  transport is Lattice lattice With Z 2818379a7f0f construction uses the P2 M Formalism Main Notions Bridge Lemma  transport is Lattice lattice With Z 2818379a7f0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L42-L53

import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__transport_isLattice_latticeWithZ_2818379a7f0f (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (hγ : γ ∈ isom (D.sp.X 0).hT) (Λ : LatV D)
    (hΛ : IsRowLat D F0 Λ) :
    IsRowLat D F0 (gmap (extendByIdentity D γ) Λ) ∧
      latticeWithZ D F0 (gmap (extendByIdentity D γ) Λ) = gmap (extendByOne D γ) (latticeWithZ D F0 Λ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«transport_isLattice_latticeWithZ» := P2M_Formalism_MainNotions_BridgeLemma__transport_isLattice_latticeWithZ_2818379a7f0f
