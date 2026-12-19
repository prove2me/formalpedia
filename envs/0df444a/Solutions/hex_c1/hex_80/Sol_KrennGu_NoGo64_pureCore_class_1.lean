-- Prove2me | solution 1 for KrennGu.NoGo64.pureCore_class_1
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:39:14.152278+00:00
-- url     : https://prove2.me/submissions/0195fc22-acf3-4953-a2a4-469908e0e3d7

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge

set_option autoImplicit false

namespace KrennGu.NoGo64

def cls1_S : Fin 6 → Fin 6 := mkS 0 0 0 0 0 1
def cls1_a0 : Nat := 32767
def cls1_a1 : Nat := 5871
def cls1_a2 : Nat := 0
def cls1_a3 : Nat := 0
def cls1_o0 : List Nat := [0]
def cls1_o1 : List Nat := [16384, 8192, 2048, 256, 16]
def cls1_o2 : List Nat := [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]
def cls1_o3 : List Nat := [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]
def cls1_aut : List (P6 × P4) := [
  ((0,1,2,3,4,5), (0,1,2,3)),
  ((0,1,2,4,3,5), (0,1,2,3)),
  ((0,1,3,2,4,5), (0,1,2,3)),
  ((0,1,3,4,2,5), (0,1,2,3)),
  ((0,1,4,2,3,5), (0,1,2,3)),
  ((0,1,4,3,2,5), (0,1,2,3)),
  ((0,2,1,3,4,5), (0,1,2,3)),
  ((0,2,1,4,3,5), (0,1,2,3)),
  ((0,2,3,1,4,5), (0,1,2,3)),
  ((0,2,3,4,1,5), (0,1,2,3)),
  ((0,2,4,1,3,5), (0,1,2,3)),
  ((0,2,4,3,1,5), (0,1,2,3)),
  ((0,3,1,2,4,5), (0,1,2,3)),
  ((0,3,1,4,2,5), (0,1,2,3)),
  ((0,3,2,1,4,5), (0,1,2,3)),
  ((0,3,2,4,1,5), (0,1,2,3)),
  ((0,3,4,1,2,5), (0,1,2,3)),
  ((0,3,4,2,1,5), (0,1,2,3)),
  ((0,4,1,2,3,5), (0,1,2,3)),
  ((0,4,1,3,2,5), (0,1,2,3)),
  ((0,4,2,1,3,5), (0,1,2,3)),
  ((0,4,2,3,1,5), (0,1,2,3)),
  ((0,4,3,1,2,5), (0,1,2,3)),
  ((0,4,3,2,1,5), (0,1,2,3)),
  ((1,0,2,3,4,5), (0,1,2,3)),
  ((1,0,2,4,3,5), (0,1,2,3)),
  ((1,0,3,2,4,5), (0,1,2,3)),
  ((1,0,3,4,2,5), (0,1,2,3)),
  ((1,0,4,2,3,5), (0,1,2,3)),
  ((1,0,4,3,2,5), (0,1,2,3)),
  ((1,2,0,3,4,5), (0,1,2,3)),
  ((1,2,0,4,3,5), (0,1,2,3)),
  ((1,2,3,0,4,5), (0,1,2,3)),
  ((1,2,3,4,0,5), (0,1,2,3)),
  ((1,2,4,0,3,5), (0,1,2,3)),
  ((1,2,4,3,0,5), (0,1,2,3)),
  ((1,3,0,2,4,5), (0,1,2,3)),
  ((1,3,0,4,2,5), (0,1,2,3)),
  ((1,3,2,0,4,5), (0,1,2,3)),
  ((1,3,2,4,0,5), (0,1,2,3)),
  ((1,3,4,0,2,5), (0,1,2,3)),
  ((1,3,4,2,0,5), (0,1,2,3)),
  ((1,4,0,2,3,5), (0,1,2,3)),
  ((1,4,0,3,2,5), (0,1,2,3)),
  ((1,4,2,0,3,5), (0,1,2,3)),
  ((1,4,2,3,0,5), (0,1,2,3)),
  ((1,4,3,0,2,5), (0,1,2,3)),
  ((1,4,3,2,0,5), (0,1,2,3)),
  ((2,0,1,3,4,5), (0,1,2,3)),
  ((2,0,1,4,3,5), (0,1,2,3)),
  ((2,0,3,1,4,5), (0,1,2,3)),
  ((2,0,3,4,1,5), (0,1,2,3)),
  ((2,0,4,1,3,5), (0,1,2,3)),
  ((2,0,4,3,1,5), (0,1,2,3)),
  ((2,1,0,3,4,5), (0,1,2,3)),
  ((2,1,0,4,3,5), (0,1,2,3)),
  ((2,1,3,0,4,5), (0,1,2,3)),
  ((2,1,3,4,0,5), (0,1,2,3)),
  ((2,1,4,0,3,5), (0,1,2,3)),
  ((2,1,4,3,0,5), (0,1,2,3)),
  ((2,3,0,1,4,5), (0,1,2,3)),
  ((2,3,0,4,1,5), (0,1,2,3)),
  ((2,3,1,0,4,5), (0,1,2,3)),
  ((2,3,1,4,0,5), (0,1,2,3)),
  ((2,3,4,0,1,5), (0,1,2,3)),
  ((2,3,4,1,0,5), (0,1,2,3)),
  ((2,4,0,1,3,5), (0,1,2,3)),
  ((2,4,0,3,1,5), (0,1,2,3)),
  ((2,4,1,0,3,5), (0,1,2,3)),
  ((2,4,1,3,0,5), (0,1,2,3)),
  ((2,4,3,0,1,5), (0,1,2,3)),
  ((2,4,3,1,0,5), (0,1,2,3)),
  ((3,0,1,2,4,5), (0,1,2,3)),
  ((3,0,1,4,2,5), (0,1,2,3)),
  ((3,0,2,1,4,5), (0,1,2,3)),
  ((3,0,2,4,1,5), (0,1,2,3)),
  ((3,0,4,1,2,5), (0,1,2,3)),
  ((3,0,4,2,1,5), (0,1,2,3)),
  ((3,1,0,2,4,5), (0,1,2,3)),
  ((3,1,0,4,2,5), (0,1,2,3)),
  ((3,1,2,0,4,5), (0,1,2,3)),
  ((3,1,2,4,0,5), (0,1,2,3)),
  ((3,1,4,0,2,5), (0,1,2,3)),
  ((3,1,4,2,0,5), (0,1,2,3)),
  ((3,2,0,1,4,5), (0,1,2,3)),
  ((3,2,0,4,1,5), (0,1,2,3)),
  ((3,2,1,0,4,5), (0,1,2,3)),
  ((3,2,1,4,0,5), (0,1,2,3)),
  ((3,2,4,0,1,5), (0,1,2,3)),
  ((3,2,4,1,0,5), (0,1,2,3)),
  ((3,4,0,1,2,5), (0,1,2,3)),
  ((3,4,0,2,1,5), (0,1,2,3)),
  ((3,4,1,0,2,5), (0,1,2,3)),
  ((3,4,1,2,0,5), (0,1,2,3)),
  ((3,4,2,0,1,5), (0,1,2,3)),
  ((3,4,2,1,0,5), (0,1,2,3)),
  ((4,0,1,2,3,5), (0,1,2,3)),
  ((4,0,1,3,2,5), (0,1,2,3)),
  ((4,0,2,1,3,5), (0,1,2,3)),
  ((4,0,2,3,1,5), (0,1,2,3)),
  ((4,0,3,1,2,5), (0,1,2,3)),
  ((4,0,3,2,1,5), (0,1,2,3)),
  ((4,1,0,2,3,5), (0,1,2,3)),
  ((4,1,0,3,2,5), (0,1,2,3)),
  ((4,1,2,0,3,5), (0,1,2,3)),
  ((4,1,2,3,0,5), (0,1,2,3)),
  ((4,1,3,0,2,5), (0,1,2,3)),
  ((4,1,3,2,0,5), (0,1,2,3)),
  ((4,2,0,1,3,5), (0,1,2,3)),
  ((4,2,0,3,1,5), (0,1,2,3)),
  ((4,2,1,0,3,5), (0,1,2,3)),
  ((4,2,1,3,0,5), (0,1,2,3)),
  ((4,2,3,0,1,5), (0,1,2,3)),
  ((4,2,3,1,0,5), (0,1,2,3)),
  ((4,3,0,1,2,5), (0,1,2,3)),
  ((4,3,0,2,1,5), (0,1,2,3)),
  ((4,3,1,0,2,5), (0,1,2,3)),
  ((4,3,1,2,0,5), (0,1,2,3)),
  ((4,3,2,0,1,5), (0,1,2,3)),
  ((4,3,2,1,0,5), (0,1,2,3)),
]
def cls1_wit : ValTree := ValTree.node 153201595117993984 20 (ValTree.node 45194396815589376 8 (ValTree.node 27320735794462720 8 (ValTree.node 23098611210387456 50 (ValTree.node 23087546770653184 116 (ValTree.node 23083224959811584 97 (ValTree.node 23082327311646720 112 (ValTree.node 23082327043211264 75 (ValTree.node 23082326841884672 70 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 23083224691376128 82 (ValTree.node 23083224431329280 40 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 23085623699046400 118 (ValTree.node 23085623430610944 94 (ValTree.node 23085623229284352 51 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 23087546502217728 92 (ValTree.node 23087546242170880 29 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 23090845305536512 110 (ValTree.node 23089787669839872 96 (ValTree.node 23089787200077824 58 (ValTree.node 23089787141357568 34 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 23090844835774464 68 (ValTree.node 23090844777054208 28 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 23098579199459328 74 (ValTree.node 23098578998132736 56 (ValTree.node 23098578939412480 32 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 23098611151667200 38 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 27309671152877568 90 (ValTree.node 27305413766545408 76 (ValTree.node 27304258420342784 81 (ValTree.node 27304258219016192 71 (ValTree.node 23098611411714048 80 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 27305413498634240 16 (ValTree.node 27304258688778240 113 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 27307522595487744 95 (ValTree.node 27307522394161152 57 (ValTree.node 27305414034980864 103 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 27309670884966400 5 (ValTree.node 27307522863923200 119 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 27312969486434304 66 (ValTree.node 27312008487501824 52 (ValTree.node 27312008420917248 10 (ValTree.node 27309671421313024 114 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 27312969419849728 4 (ValTree.node 27312008957263872 102 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 27320703648792576 56 (ValTree.node 27320703582208000 14 (ValTree.node 27312969956196352 108 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 27320703850119168 74 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 38861177895256064 72 (ValTree.node 38850144937967616 27 (ValTree.node 38845887551635456 46 (ValTree.node 38844380076834816 64 (ValTree.node 27320736062373888 80 (ValTree.node 27320735861047296 50 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 38844380546596864 99 (ValTree.node 38844380278161408 88 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 38848221925081088 53 (ValTree.node 38845888080117760 106 (ValTree.node 38845887811682304 73 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 38848222394843136 118 (ValTree.node 38848222126407680 94 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 38852482473918464 44 (ValTree.node 38852385837154304 34 (ValTree.node 38850145466449920 116 (ValTree.node 38850145198014464 92 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 38852386365636608 98 (ValTree.node 38852385895874560 58 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 38861177635209216 32 (ValTree.node 38852483002400768 104 (ValTree.node 38852482532638720 52 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 38861177693929472 56 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 45181183616614400 95 (ValTree.node 45177438673567744 105 (ValTree.node 38861690070106112 86 (ValTree.node 38861689868779520 62 (ValTree.node 38861689810059264 26 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45177438405132288 89 (ValTree.node 45177438203805696 65 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 45179010631598080 100 (ValTree.node 45179010363162624 79 (ValTree.node 45179010095251456 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45181183415287808 59 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45185572871864320 58 (ValTree.node 45183332174004224 90 (ValTree.node 45183331906093056 3 (ValTree.node 45181183885049856 119 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45185572805279744 20 (ValTree.node 45183332442439680 114 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 45185669508628480 52 (ValTree.node 45185669442043904 10 (ValTree.node 45185573341626368 98 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45185669978390528 104 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 76711827832569856 4 (ValTree.node 74600766043586560 108 (ValTree.node 74595318422831104 33 (ValTree.node 74591573211348992 47 (ValTree.node 45194876778184704 2 (ValTree.node 45194397083500544 78 (ValTree.node 45194396882173952 50 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45194877046095872 84 (ValTree.node 45194876844769280 60 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 74592247513350144 17 (ValTree.node 74591573739831296 107 (ValTree.node 74591573471395840 87 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 74592248049696768 109 (ValTree.node 74592247781261312 77 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 74599804508307456 10 (ValTree.node 74595543900749824 11 (ValTree.node 74595318951313408 117 (ValTree.node 74595318682877952 93 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 74595544437096448 115 (ValTree.node 74595544168660992 91 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 74600765507239936 4 (ValTree.node 74599805044654080 102 (ValTree.node 74599804516171776 42 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 74600765515104256 28 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 76703116833062912 83 (ValTree.node 74609012112359424 86 (ValTree.node 74608499937509376 72 (ValTree.node 74608499677462528 32 (ValTree.node 74608499669598208 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 74609011852312576 26 (ValTree.node 74609011844448256 2 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 76702764914180096 101 (ValTree.node 76702764645744640 85 (ValTree.node 76702764377833472 23 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 76703116573016064 41 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76706606493990912 91 (ValTree.node 76706381008207872 93 (ValTree.node 76706380748161024 35 (ValTree.node 76703117101498368 111 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 76706606226079744 9 (ValTree.node 76706381276643328 117 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 76710770204737536 34 (ValTree.node 76710770196873216 18 (ValTree.node 76706606762426368 115 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 76710770733219840 96 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 145812974152450048 104 (ValTree.node 145805416687730688 70 (ValTree.node 76720074169778176 2 (ValTree.node 76719594207182848 8 (ValTree.node 76711828368916480 110 (ValTree.node 76711827840434176 28 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 76719594475094016 78 (ValTree.node 76719594215047168 36 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 145804871226884096 64 (ValTree.node 76720074437689344 84 (ValTree.node 76720074177642496 26 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 145804871696646144 101 (ValTree.node 145804871428210688 88 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 145806378701684736 46 (ValTree.node 145806314277175296 40 (ValTree.node 145805417157492736 112 (ValTree.node 145805416889057280 77 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 145806314805657600 100 (ValTree.node 145806314537222144 82 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 145812973623967744 44 (ValTree.node 145806379230167040 106 (ValTree.node 145806378961731584 76 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 145812973682688000 49 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 153193460717846528 89 (ValTree.node 145821701257560064 80 (ValTree.node 145813935151382528 110 (ValTree.node 145813934681620480 68 (ValTree.node 145813934622900224 25 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 145821701056233472 48 (ValTree.node 145821700997513216 38 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 145822181220155392 86 (ValTree.node 145822181018828800 62 (ValTree.node 145822180960108544 24 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 153193460516519936 65 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 153195032675876864 82 (ValTree.node 153193941754183680 83 (ValTree.node 153193941552857088 71 (ValTree.node 153193460986281984 107 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 153195032407965696 22 (ValTree.node 153193942022619136 113 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 153195097100386304 76 (ValTree.node 153195096832475136 16 (ValTree.node 153195032944312320 100 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 153195097368821760 106 (ValTree.leaf) (ValTree.leaf)))))))) (ValTree.node 324296633875955712 19 (ValTree.node 289640091792965632 16 (ValTree.node 216209345707245568 112 (ValTree.node 216208670868897792 47 (ValTree.node 153210386916048896 14 (ValTree.node 153202652753690624 1 (ValTree.node 153201595654340608 98 (ValTree.node 153201595184578560 55 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 153202653290037248 108 (ValTree.node 153202652820275200 66 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 153210899090898944 0 (ValTree.node 153210387183960064 74 (ValTree.node 153210386982633472 54 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 153210899358810112 84 (ValTree.node 153210899157483520 60 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 216209151905234944 41 (ValTree.node 216208799710052352 23 (ValTree.node 216208671397380096 107 (ValTree.node 216208671128944640 89 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 216208800246398976 101 (ValTree.node 216208799977963520 88 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 216209345170898944 17 (ValTree.node 216209152433717248 113 (ValTree.node 216209152165281792 83 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 216209345438810112 77 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 216225629547266048 36 (ValTree.node 216216902702202880 102 (ValTree.node 216216806065438720 96 (ValTree.node 216216805536956416 31 (ValTree.node 216216805529092096 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 216216902173720576 42 (ValTree.node 216216902165856256 7 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 216225597595058176 72 (ValTree.node 216225597335011328 30 (ValTree.node 216225597327147008 12 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 216225629539401728 6 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 289638936513347584 69 (ValTree.node 289638455477010432 63 (ValTree.node 289638455418290176 45 (ValTree.node 216225629807312896 78 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 289638936454627328 39 (ValTree.node 289638455946772480 105 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 289639129786875904 67 (ValTree.node 289639129720291328 17 (ValTree.node 289638936983109632 111 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 289639130256637952 109 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 292805723744632832 109 (ValTree.node 289655894051389440 0 (ValTree.node 289644349179297792 5 (ValTree.node 289642426107691008 11 (ValTree.node 289640092329312256 103 (ValTree.node 289640091800829952 43 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 289642426644037632 115 (ValTree.node 289642426174275584 53 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 289655414088794112 6 (ValTree.node 289644349715644416 114 (ValTree.node 289644349187162112 29 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 289655414155378688 48 (ValTree.node 289655414096658432 38 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 292805529942622208 41 (ValTree.node 292805177747439616 21 (ValTree.node 289655894117974016 62 (ValTree.node 289655894059253760 24 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 292805178283786240 99 (ValTree.node 292805177814024192 61 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 292805723208286208 15 (ValTree.node 292805530471104512 111 (ValTree.node 292805530001342464 69 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 292805723274870784 67 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 292821975372398592 30 (ValTree.node 292808794646249472 117 (ValTree.node 292806621392797696 97 (ValTree.node 292806620864315392 40 (ValTree.node 292806620856451072 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 292808794176487424 59 (ValTree.node 292808794117767168 35 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 292810943203639296 116 (ValTree.node 292810942675156992 29 (ValTree.node 292810942667292672 5 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 292821975364534272 14 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 324295061984509952 65 (ValTree.node 292822487547248640 24 (ValTree.node 292822487539384320 0 (ValTree.node 292821975431118848 54 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 324295061925789696 45 (ValTree.node 292822487605968896 60 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 324295190833528832 64 (ValTree.node 324295190766944256 21 (ValTree.node 324295062454272000 105 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 324295191303290880 99 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 578783754085466112 21 (ValTree.node 577728223190712320 85 (ValTree.node 324311988384038912 12 (ValTree.node 324298807137271808 35 (ValTree.node 324296698300465152 13 (ValTree.node 324296634412302336 97 (ValTree.node 324296633883820032 37 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 324296698836811776 103 (ValTree.node 324296698308329472 43 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 324299032615190528 11 (ValTree.node 324298807665754112 119 (ValTree.node 324298807195992064 59 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 324299033151537152 118 (ValTree.node 324299032681775104 53 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 577728094081646592 45 (ValTree.node 324312020596293632 6 (ValTree.node 324311988450623488 54 (ValTree.node 324311988391903232 30 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 324312020662878208 48 (ValTree.node 324312020604157952 36 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 577728222922801152 23 (ValTree.node 577728094341693440 87 (ValTree.node 577728094140366848 63 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 577728222989385728 61 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 577733987850518528 27 (ValTree.node 577729666299723776 79 (ValTree.node 577728575378030592 81 (ValTree.node 577728575176704000 69 (ValTree.node 577728575117983744 39 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 577729666039676928 37 (ValTree.node 577729666031812608 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 577732065038958592 91 (ValTree.node 577732064837632000 51 (ValTree.node 577732064771047424 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 577733987842654208 3 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 577737286385401856 25 (ValTree.node 577736325386469376 44 (ValTree.node 577736325378605056 7 (ValTree.node 577733988110565376 90 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 577737286377537536 1 (ValTree.node 577736325445189632 49 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 578783625303031808 63 (ValTree.node 578783625244311552 47 (ValTree.node 577737286444122112 68 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 578783625504358400 87 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 594511520864403456 81 (ValTree.node 578789519005319168 3 (ValTree.node 578785261618987008 13 (ValTree.node 578784299546312704 15 (ValTree.node 578783754353377280 85 (ValTree.node 578783754152050688 61 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 578784299814223872 75 (ValTree.node 578784299612897280 67 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 578787370455793664 33 (ValTree.node 578785261886898176 73 (ValTree.node 578785261626851328 46 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 578787370715840512 93 (ValTree.node 578787370514513920 57 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 578792817540202496 1 (ValTree.node 578791759904505856 20 (ValTree.node 578789519273230336 92 (ValTree.node 578789519013183488 27 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 578791759971090432 55 (ValTree.node 578791759912370176 31 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 594511520604356608 39 (ValTree.node 578792817606787072 66 (ValTree.node 578792817548066816 25 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 594511520663076864 71 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 594514784838221824 57 (ValTree.node 594512611786096640 79 (ValTree.node 594511714137931776 75 (ValTree.node 594511713936605184 70 (ValTree.node 594511713870020608 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 594512611526049792 37 (ValTree.node 594512611518185472 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 594512676210606080 73 (ValTree.node 594512675950559232 43 (ValTree.node 594512675942694912 13 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 594514784779501568 33 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 594519174236078080 31 (ValTree.node 594515010324004864 51 (ValTree.node 594515010257420288 9 (ValTree.node 594514785039548416 95 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 594519174228213760 18 (ValTree.node 594515010525331456 94 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))) (ValTree.node 594519270872842240 42 (ValTree.node 594519270864977920 7 (ValTree.node 594519174294798336 55 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 594519270931562496 49 (ValTree.leaf) (ValTree.leaf))))))))
def cls1_certs : List (Nat × Nat × Nat × Nat × List Step) := [
  (0, 16, 16897, 4354, [Step.forceMono 1 6, Step.forceMono 1 10, Step.contraNM 3546 3]),
  (0, 16, 16897, 8322, [Step.contraNM 1965 14]),
  (0, 16, 16897, 8232, [Step.forceMono 1 6, Step.forceMono 1 10, Step.contraNM 2679 1]),
]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls1_cov : checkOrbitCoverage cls1_S cls1_a0 cls1_a1 cls1_a2 cls1_a3 cls1_o0 cls1_o1 cls1_o2 cls1_o3 cls1_aut cls1_wit (buildTreeFromList cls1_certs) = true := by rfl
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls1_ok : cls1_certs.all (fun ⟨m0, m1, m2, m3, tr⟩ =>
    decide (m0 < 32768 ∧ m1 < 32768 ∧ m2 < 32768) &&
    checkTrace (fastInitMask cls1_S (mkM m0 m1 m2 m3)) (fastInitForced (mkM m0 m1 m2 m3)) tr) = true := by rfl

end KrennGu.NoGo64

open KrennGu KrennGu.NoGo64 in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (mkS 0 0 0 0 0 1 u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False :=
  checkClass_sound W hW cls1_S v_of hpure cls1_a0 cls1_a1 cls1_a2 cls1_a3 cls1_o0 cls1_o1 cls1_o2 cls1_o3 cls1_aut cls1_wit cls1_certs cls1_cov cls1_ok
