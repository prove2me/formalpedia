-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.bKa_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:53:20.135256+00:00
-- url     : https://prove2.me/submissions/86f25da9-1762-4369-a814-2138cf35878c

import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_01.hex_d1.Def_Formalism_AdmissibleDesigns_HomeoKOf
import Theorems.hex_78.hex_99.Thm_Formalism_MainNotions_N_KBKa_homeoK_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_b4.Thm_Formalism_MainNotions_N_KBKa_bk_a_of_admitted_bk_a
import Theorems.hex_6f.hex_d1.Thm_Formalism_MainNotions_N_KBKa_rowIn_of
import Theorems.hex_3e.hex_06.Thm_Formalism_MainNotions_N_KBKa_topMatch_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (n n' : Type) [Fintype n] [Fintype n']
    (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (n → FractionRing (D.nd.O i))
      (n' → FractionRing (D.nd.O i)))
    [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
    [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
    [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
    [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
    (hBK : LargeLevelLemmas.BlochKatoAnnihilators i) (hG : K.SelfGood i) {w : ℕ} (hw : w ∈ K.rowsN i dc)
    (hreal : Formalism.RepresentationBoundsCohomology.FIN.RealLat (Dat w))
    (hε : ∀ g : ↥(Γn i dc w), (Dat w).ε g = epsU D.nd i (g : GE D.nd))
    (hF : IsOpenEmbedding (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))))
    (hdr : ∀ hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i),
      IsDR (Br.PD D.loc D.nbr i _ hn) (repL (eK (D.nbr i _ hn)) (Dat w).ρT (Br.iota D.nbr i _ hn))) :
    BKa i dc (fun _ => n → FractionRing (D.nd.O i)) (fun _ => n' → FractionRing (D.nd.O i)) Dat w :=
  bk_a_of_admitted_bk_a i dc _ _ Dat hBK hG hw hreal
    (rowIn_of i dc _ _ Dat hε (fun hn => ⟨homeoK_of (D.nbr i _ hn) hF,
      topMatch_pi (eK (D.nbr i _ hn)) n (homeoK_of (D.nbr i _ hn) hF),
      topMatch_pi (eK (D.nbr i _ hn)) n' (homeoK_of (D.nbr i _ hn) hF)⟩) hdr)
end Formalism.MainNotions.N.KBKa
