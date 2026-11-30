-- Prove2me | Theorems.hex_13.hex_77.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_tanV_comp_jetMap
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig.tanV_comp_jetMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:08.012725+00:00
-- url     : https://prove2.me/theorems/137737b9-daf5-56d5-bc41-25b8d8f5ee5c
-- title:
--   Lin Eig: tan V comp jet Map
-- statement:
--   The Lin Eig construction uses the tan V comp jet Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L72-L85

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_ef.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegreeOneStatement
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {S : Type} [CommRing S] {κ : Type}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig.tanV_comp_jetMap {κ' : Type} [Fintype κ'] [DecidableEq κ'] (φ : κ → MvPolynomial κ' S)
    (hφ : ∀ i, φ i ∈ orig S κ') (v : κ' → S) :
    (tanV v).comp (jetMap φ hφ : Jet S κ (0 + 1) →ₐ[S] Jet S κ' (0 + 1)) =
      tanV (fun i => ∑ j, MvPolynomial.coeff (Finsupp.single j 1) (φ i) * v j) := by sorry
